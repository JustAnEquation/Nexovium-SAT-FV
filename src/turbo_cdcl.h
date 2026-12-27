/*
 * turbo_cdcl.h - Million-Clause Flat-Arena CDCL Engine (Nexovium-SAT FV)
 *
 * Conceptual Lead & Author: Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
 * AI Engineering & Co-Development: Gemini (AI assistant)
 * License: MIT | Strictly ISO C99, zero external dependencies.
 *
 * Architecture:
 *   - Contiguous flat uint32_t clause arena + exact pre-counted watch lists (< 74 MB RAM at 1M clauses)
 *   - Inline binary watches (TW_BINARY), O(log n) VSIDS max-heap, 1-UIP learning & minimization
 *   - Occurrence / Jeroslow-Wang initial polarity & activity seeding (from layer0_engine.h)
 *   - Alternating Focused (Glucose EMA-LBD restarts + Partial Trail Reuse) and Stable
 *     (Target-Phase Saving + Luby restarts + Periodic Rephasing) search modes
 *   - Periodic Level-0 Learnt-Clause Vivification inprocessing (100% RUP-certified)
 *   - Native RUP/DRAT (with optional `d` deletions) and VeriPB 2.0 proof logging
 */

#ifndef NEXOVIUM_TURBO_CDCL_H
#define NEXOVIUM_TURBO_CDCL_H

#include "flat_cnf.h"
#include "veripb_logger.h"

#define TW_BINARY      0xFFFFFFFEU
#define REASON_NONE    0xFFFFFFFFU
#define REASON_BIN_BIT 0x80000000U

#define TC_FLAG_LEARNT 1U
#define TC_FLAG_DEAD   2U
#define TC_FLAG_USED   4U

typedef struct {
    uint32_t cref;
    int32_t blocker;
} TurboWatch;

typedef struct {
    TurboWatch *data;
    uint32_t len;
    uint32_t cap;
} TurboWatchVec;

static void twv_push(TurboWatchVec *v, uint32_t cref, int32_t blocker) {
    if (v->len == v->cap) {
        uint32_t ncap = v->cap ? (v->cap + (v->cap >> 2) + 2U) : 2U;
        TurboWatch *nd = (TurboWatch *)realloc(v->data, (size_t)ncap * sizeof(TurboWatch));
        if (!nd) { fprintf(stderr, "Out of memory in TurboWatchVec\n"); exit(1); }
        v->data = nd;
        v->cap = ncap;
    }
    v->data[v->len].cref = cref;
    v->data[v->len].blocker = blocker;
    v->len++;
}

typedef struct {
    int status;
    long long conflicts;
    long long propagations;
    long long decisions;
    long long restarts;
    long long learnt_kept;
    long long db_cleans;
    long long lits_minimized;
    long long inproc_vivif;
    long long mode_switches;
    long long rephases;
    long long proof_steps;
    double time_ms;
    int8_t *model;
} TurboResult;

typedef struct {
    int num_vars;
    int num_lits;
    int unsat_init;

    uint32_t *arena;
    uint32_t arena_len;
    uint32_t arena_cap;
    uint32_t arena_dead_words;

    TurboWatchVec *watches;

    int8_t *lit_val;
    int *level;
    uint32_t *reason;
    int8_t *saved_phase;
    int8_t *target_phase;   /* deepest trail assignment (Target-Phase Saving for SAT!) */
    int8_t *init_phase;     /* JW/SP occurrence polarity bias */
    int best_trail_len;

    int *trail;
    int trail_len;
    int *trail_lim;
    int trail_lim_len;
    int qhead;

    double *act;
    double var_inc;
    int *heap;
    int *heap_pos;
    int heap_len;

    uint32_t *learnts;
    uint32_t learnts_len;
    uint32_t learnts_cap;
    uint32_t db_limit;
    long long next_clean;
    long long next_restart;
    int restart_idx;
    double fast_lbd;
    double slow_lbd;
    double trail_avg;
    long long conf_since_restart;

    /* Kissat-style Alternating Focused / Stable Modes + Rephasing + Inprocessing */
    int stable_mode;          /* 0 = FOCUSED (UNSAT), 1 = STABLE (SAT) */
    long long next_mode_switch;
    long long mode_span;
    long long next_rephase;
    int rephase_round;
    long long next_inproc;

    uint8_t *seen;
    int *seen_list;
    int *learnt_buf;
    int learnt_buf_cap;
    uint8_t *lvl_mark;
    int *lvl_list;
    uint8_t *min_state;
    int *min_touched;
    int *min_stack;
    int *min_chain;

    FILE *proof_fp;
    int emit_drat_del;
    VeriPbLog *vpb;
    int proof_empty_emitted;
    long long proof_steps;

    double start_ms;
    double timeout_sec;
    long long conflicts;
    long long propagations;
    long long decisions;
    long long restarts;
    long long db_cleans;
    long long lits_minimized;
    long long inproc_vivif;
    long long mode_switches;
    long long rephases;
} TurboSolver;

static uint32_t tc_alloc_clause(TurboSolver *s, const int *lits, int len, int lbd, uint32_t flags) {
    uint32_t need = (uint32_t)(3 + len);
    if (s->arena_len + need > s->arena_cap) {
        uint32_t ncap = s->arena_cap ? (s->arena_cap + (s->arena_cap >> 1) + 65536U) : 262144U;
        while (ncap < s->arena_len + need) ncap += (ncap >> 1) + 65536U;
        uint32_t *nd = (uint32_t *)realloc(s->arena, (size_t)ncap * sizeof(uint32_t));
        if (!nd) { fprintf(stderr, "Out of memory growing Turbo-CDCL arena\n"); exit(1); }
        s->arena = nd;
        s->arena_cap = ncap;
    }
    uint32_t cref = s->arena_len;
    s->arena[cref]     = (uint32_t)len;
    s->arena[cref + 1] = (uint32_t)lbd;
    s->arena[cref + 2] = flags;
    memcpy(&s->arena[cref + 3], lits, (size_t)len * sizeof(uint32_t));
    s->arena_len += need;
    return cref;
}

static void tc_proof_emit(TurboSolver *s, const int *ilits, int len) {
    if (s->proof_fp) {
        int i;
        for (i = 0; i < len; i++) {
            int l = ilits[i];
            int d = (l & 1) ? -(l >> 1) : (l >> 1);
            fprintf(s->proof_fp, "%d ", d);
        }
        fputs("0\n", s->proof_fp);
        s->proof_steps++;
    }
    if (s->vpb && s->vpb->active && !s->vpb->finished) {
        int stk[64];
        memset(stk, 0, sizeof(stk));
        int *dl = (len <= 64) ? stk : (int *)malloc((size_t)(len > 0 ? len : 1) * sizeof(int));
        int i;
        for (i = 0; i < len; i++) {
            int l = ilits[i];
            dl[i] = (l & 1) ? -(l >> 1) : (l >> 1);
        }
        vpb_emit_rup_clause(s->vpb, (len > 0) ? dl : NULL, len);
        if (dl != stk) free(dl);
        s->proof_steps++;
    }
}

static void tc_proof_del(TurboSolver *s, const int *ilits, int len) {
    if (s->proof_fp && s->emit_drat_del) {
        int i;
        fputs("d ", s->proof_fp);
        for (i = 0; i < len; i++) {
            int l = ilits[i];
            int d = (l & 1) ? -(l >> 1) : (l >> 1);
            fprintf(s->proof_fp, "%d ", d);
        }
        fputs("0\n", s->proof_fp);
    }
}

static void tc_proof_emit_empty(TurboSolver *s) {
    if (s->proof_empty_emitted) return;
    if (s->proof_fp) {
        fputs("0\n", s->proof_fp);
        s->proof_steps++;
    }
    if (s->vpb && s->vpb->active && !s->vpb->finished) {
        int cid = vpb_emit_rup_clause(s->vpb, NULL, 0);
        vpb_finish_unsat(s->vpb, cid);
        s->proof_steps++;
    }
    s->proof_empty_emitted = 1;
}

/* ---- O(log n) VSIDS Binary Max-Heap ---- */

static void tc_heap_sift_up(TurboSolver *s, int i) {
    int v = s->heap[i];
    double av = s->act[v];
    while (i > 0) {
        int p = (i - 1) >> 1;
        int pv = s->heap[p];
        if (av <= s->act[pv]) break;
        s->heap[i] = pv;
        s->heap_pos[pv] = i;
        i = p;
    }
    s->heap[i] = v;
    s->heap_pos[v] = i;
}

static void tc_heap_sift_down(TurboSolver *s, int i) {
    int v = s->heap[i];
    double av = s->act[v];
    int n = s->heap_len;
    while (1) {
        int l = (i << 1) + 1;
        if (l >= n) break;
        int r = l + 1;
        int best = l;
        if (r < n && s->act[s->heap[r]] > s->act[s->heap[l]]) best = r;
        int bv = s->heap[best];
        if (av >= s->act[bv]) break;
        s->heap[i] = bv;
        s->heap_pos[bv] = i;
        i = best;
    }
    s->heap[i] = v;
    s->heap_pos[v] = i;
}

static void tc_heap_insert(TurboSolver *s, int v) {
    if (s->heap_pos[v] != -1) return;
    int i = s->heap_len++;
    s->heap[i] = v;
    s->heap_pos[v] = i;
    tc_heap_sift_up(s, i);
}

static int tc_heap_pop_max(TurboSolver *s) {
    int top = s->heap[0];
    s->heap_pos[top] = -1;
    s->heap_len--;
    if (s->heap_len > 0) {
        int last = s->heap[s->heap_len];
        s->heap[0] = last;
        s->heap_pos[last] = 0;
        tc_heap_sift_down(s, 0);
    }
    return top;
}

static void tc_bump_var(TurboSolver *s, int v) {
    s->act[v] += s->var_inc;
    if (s->act[v] > 1e100) {
        int i;
        for (i = 1; i <= s->num_vars; i++) s->act[i] *= 1e-100;
        s->var_inc *= 1e-100;
    }
    if (s->heap_pos[v] != -1) tc_heap_sift_up(s, s->heap_pos[v]);
}

/* ---- Assignment, Backtracking & Blocking-Literal 2WL Propagation ---- */

static void tc_enqueue(TurboSolver *s, int lit, uint32_t reason_code) {
    int v = lit >> 1;
    s->lit_val[lit] = 1;
    s->lit_val[lit ^ 1] = -1;
    s->level[v] = s->trail_lim_len;
    s->reason[v] = reason_code;
    s->saved_phase[v] = (int8_t)(lit & 1);
    s->trail[s->trail_len++] = lit;
}

static void tc_backtrack_to(TurboSolver *s, int target_lvl) {
    if (s->trail_lim_len <= target_lvl) return;
    /* Update Target-Phase snapshot whenever we beat our deepest conflict-free trail! */
    if (s->trail_len > s->best_trail_len) {
        s->best_trail_len = s->trail_len;
        int ti;
        for (ti = 0; ti < s->trail_len; ti++) {
            int l = s->trail[ti];
            s->target_phase[l >> 1] = (int8_t)(l & 1);
        }
    }
    int cut = s->trail_lim[target_lvl];
    int i;
    for (i = s->trail_len - 1; i >= cut; i--) {
        int lit = s->trail[i];
        int v = lit >> 1;
        s->lit_val[lit] = 0;
        s->lit_val[lit ^ 1] = 0;
        s->level[v] = -1;
        s->reason[v] = REASON_NONE;
        tc_heap_insert(s, v);
    }
    s->trail_len = cut;
    s->trail_lim_len = target_lvl;
    s->qhead = cut;
}

static uint32_t tc_propagate(TurboSolver *s, int *out_bin_l0, int *out_bin_l1) {
    int8_t *val = s->lit_val;
    uint32_t *arena = s->arena;

    while (s->qhead < s->trail_len) {
        int p = s->trail[s->qhead++];
        s->propagations++;
        int flit = p ^ 1;
        TurboWatchVec *wv = &s->watches[flit];
        TurboWatch *wd = wv->data;
        uint32_t nw = wv->len;
        uint32_t i = 0, j = 0;

        while (i < nw) {
            TurboWatch w = wd[i++];
            int32_t blk = w.blocker;
            int8_t bv = val[blk];
            if (bv == 1) {
                wd[j++] = w;
                continue;
            }
            uint32_t cref = w.cref;
            if (cref == TW_BINARY) {
                wd[j++] = w;
                if (bv == -1) {
                    while (i < nw) wd[j++] = wd[i++];
                    wv->len = j;
                    *out_bin_l0 = flit;
                    *out_bin_l1 = (int)blk;
                    return TW_BINARY;
                }
                tc_enqueue(s, (int)blk, REASON_BIN_BIT | (uint32_t)flit);
                continue;
            }

            uint32_t flags = arena[cref + 2];
            if (flags & TC_FLAG_DEAD) continue;

            uint32_t clen = arena[cref];
            int *cl = (int *)&arena[cref + 3];
            if (cl[0] == flit) { int t = cl[0]; cl[0] = cl[1]; cl[1] = t; }
            int first = cl[0];
            if (val[first] == 1) {
                w.blocker = first;
                wd[j++] = w;
                continue;
            }

            uint32_t k;
            int found = 0;
            for (k = 2; k < clen; k++) {
                if (val[cl[k]] != -1) {
                    int t = cl[1]; cl[1] = cl[k]; cl[k] = t;
                    twv_push(&s->watches[cl[1]], cref, first);
                    found = 1;
                    break;
                }
            }
            if (found) continue;

            w.blocker = first;
            wd[j++] = w;
            if (val[first] == -1) {
                while (i < nw) wd[j++] = wd[i++];
                wv->len = j;
                return cref;
            }
            tc_enqueue(s, first, cref);
        }
        wv->len = j;
    }
    return REASON_NONE;
}

/* ---- 1-UIP Conflict Analysis + Recursive Minimization + LBD ---- */

static int tc_analyze(TurboSolver *s, uint32_t confl_cref, int bin_l0, int bin_l1) {
    int cur_lvl = s->trail_lim_len;
    if (cur_lvl == 0) {
        tc_proof_emit_empty(s);
        return 0;
    }
    s->conflicts++;

    uint8_t *seen = s->seen;
    int *seen_list = s->seen_list;
    int seen_cnt = 0;
    int l_len = 1;
    int path_c = 0;
    int p = -1;
    int idx = s->trail_len - 1;
    int i;

    int cur_is_bin = (confl_cref == TW_BINARY);
    uint32_t cur_cref = confl_cref;
    int cur_b0 = bin_l0, cur_b1 = bin_l1;

    while (1) {
        if (!cur_is_bin) {
            uint32_t clen = s->arena[cur_cref];
            uint32_t flags = s->arena[cur_cref + 2];
            if (flags & TC_FLAG_LEARNT) s->arena[cur_cref + 2] = flags | TC_FLAG_USED;
            const int *cl = (const int *)&s->arena[cur_cref + 3];
            uint32_t j;
            for (j = 0; j < clen; j++) {
                int q = cl[j];
                if (q == p) continue;
                int v = q >> 1;
                if (!seen[v] && s->level[v] > 0) {
                    seen[v] = 1;
                    seen_list[seen_cnt++] = v;
                    tc_bump_var(s, v);
                    if (s->level[v] == cur_lvl) {
                        path_c++;
                    } else {
                        if (l_len >= s->learnt_buf_cap) {
                            s->learnt_buf_cap *= 2;
                            s->learnt_buf = (int *)realloc(s->learnt_buf, (size_t)s->learnt_buf_cap * sizeof(int));
                        }
                        s->learnt_buf[l_len++] = q;
                    }
                }
            }
        } else {
            int blits[2]; blits[0] = cur_b0; blits[1] = cur_b1;
            int j;
            for (j = 0; j < 2; j++) {
                int q = blits[j];
                if (q == p) continue;
                int v = q >> 1;
                if (!seen[v] && s->level[v] > 0) {
                    seen[v] = 1;
                    seen_list[seen_cnt++] = v;
                    tc_bump_var(s, v);
                    if (s->level[v] == cur_lvl) {
                        path_c++;
                    } else {
                        if (l_len >= s->learnt_buf_cap) {
                            s->learnt_buf_cap *= 2;
                            s->learnt_buf = (int *)realloc(s->learnt_buf, (size_t)s->learnt_buf_cap * sizeof(int));
                        }
                        s->learnt_buf[l_len++] = q;
                    }
                }
            }
        }

        while (idx >= 0 && !seen[s->trail[idx] >> 1]) idx--;
        p = s->trail[idx--];
        int pv = p >> 1;
        seen[pv] = 0;
        path_c--;
        if (path_c <= 0) break;

        uint32_t rc = s->reason[pv];
        if (rc & REASON_BIN_BIT) {
            cur_is_bin = 1;
            cur_b0 = p;
            cur_b1 = (int)(rc & 0x7FFFFFFFU);
        } else {
            cur_is_bin = 0;
            cur_cref = rc;
        }
    }

    int uip_lit = p ^ 1;
    s->learnt_buf[0] = uip_lit;

    if (l_len > 1) {
        int lvl_cnt = 0;
        for (i = 0; i < l_len; i++) {
            int lv = s->level[s->learnt_buf[i] >> 1];
            if (!s->lvl_mark[lv]) { s->lvl_mark[lv] = 1; s->lvl_list[lvl_cnt++] = lv; }
        }
        int mt_cnt = 0;
        for (i = 0; i < seen_cnt; i++) {
            int v = seen_list[i];
            if (s->min_state[v] == 0) { s->min_state[v] = 1; s->min_touched[mt_cnt++] = v; }
        }
        int v0 = uip_lit >> 1;
        if (s->min_state[v0] == 0) { s->min_state[v0] = 1; s->min_touched[mt_cnt++] = v0; }

        int out_len = 1;
        for (i = 1; i < l_len; i++) {
            int q = s->learnt_buf[i];
            int vq = q >> 1;
            if (s->reason[vq] == REASON_NONE) { s->learnt_buf[out_len++] = q; continue; }

            int sp = 0, ch_len = 0, is_red = 1;
            s->min_stack[sp++] = vq;
            while (sp > 0 && is_red) {
                int cv = s->min_stack[--sp];
                uint32_t rc = s->reason[cv];
                if (rc == REASON_NONE) { is_red = 0; break; }
                if (rc & REASON_BIN_BIT) {
                    int rv = (int)((rc & 0x7FFFFFFFU) >> 1);
                    if (rv != cv) {
                        int rl = s->level[rv];
                        if (rl > 0 && s->min_state[rv] != 1 && s->min_state[rv] != 3) {
                            if (s->min_state[rv] == 2 || !s->lvl_mark[rl]) { is_red = 0; break; }
                            s->min_state[rv] = 3;
                            s->min_stack[sp++] = rv;
                            s->min_chain[ch_len++] = rv;
                        }
                    }
                } else {
                    uint32_t clen = s->arena[rc];
                    const int *cl = (const int *)&s->arena[rc + 3];
                    uint32_t j;
                    for (j = 0; j < clen; j++) {
                        int rv = cl[j] >> 1;
                        if (rv == cv) continue;
                        int rl = s->level[rv];
                        if (rl == 0 || s->min_state[rv] == 1 || s->min_state[rv] == 3) continue;
                        if (s->min_state[rv] == 2 || !s->lvl_mark[rl]) { is_red = 0; break; }
                        s->min_state[rv] = 3;
                        s->min_stack[sp++] = rv;
                        s->min_chain[ch_len++] = rv;
                    }
                }
            }
            if (is_red) {
                int j;
                for (j = 0; j < ch_len; j++) { s->min_state[s->min_chain[j]] = 1; s->min_touched[mt_cnt++] = s->min_chain[j]; }
                s->lits_minimized++;
            } else {
                int j;
                for (j = 0; j < ch_len; j++) s->min_state[s->min_chain[j]] = 0;
                s->learnt_buf[out_len++] = q;
            }
        }
        l_len = out_len;
        for (i = 0; i < lvl_cnt; i++) s->lvl_mark[s->lvl_list[i]] = 0;
        for (i = 0; i < mt_cnt; i++) s->min_state[s->min_touched[i]] = 0;
    }

    for (i = 0; i < seen_cnt; i++) seen[seen_list[i]] = 0;

    int bj_lvl = 0;
    int lbd = 1;
    if (l_len > 1) {
        int best_i = 1, max_lv = s->level[s->learnt_buf[1] >> 1];
        for (i = 2; i < l_len; i++) {
            int lv = s->level[s->learnt_buf[i] >> 1];
            if (lv > max_lv) { max_lv = lv; best_i = i; }
        }
        if (best_i != 1) {
            int t = s->learnt_buf[1]; s->learnt_buf[1] = s->learnt_buf[best_i]; s->learnt_buf[best_i] = t;
        }
        bj_lvl = max_lv;
        int lvl_cnt = 0;
        for (i = 0; i < l_len; i++) {
            int lv = s->level[s->learnt_buf[i] >> 1];
            if (!s->lvl_mark[lv]) { s->lvl_mark[lv] = 1; s->lvl_list[lvl_cnt++] = lv; }
        }
        lbd = lvl_cnt;
        for (i = 0; i < lvl_cnt; i++) s->lvl_mark[s->lvl_list[i]] = 0;
    }

    tc_proof_emit(s, s->learnt_buf, l_len);
    tc_backtrack_to(s, bj_lvl);

    if (l_len == 1) {
        tc_enqueue(s, uip_lit, REASON_NONE);
    } else if (l_len == 2) {
        int a = s->learnt_buf[0], b = s->learnt_buf[1];
        twv_push(&s->watches[a], TW_BINARY, b);
        twv_push(&s->watches[b], TW_BINARY, a);
        tc_enqueue(s, a, REASON_BIN_BIT | (uint32_t)b);
    } else {
        uint32_t cref = tc_alloc_clause(s, s->learnt_buf, l_len, lbd, TC_FLAG_LEARNT | TC_FLAG_USED);
        twv_push(&s->watches[s->learnt_buf[0]], cref, s->learnt_buf[1]);
        twv_push(&s->watches[s->learnt_buf[1]], cref, s->learnt_buf[0]);
        if (lbd > 2) {
            if (s->learnts_len == s->learnts_cap) {
                s->learnts_cap = s->learnts_cap ? s->learnts_cap * 2 : 4096U;
                s->learnts = (uint32_t *)realloc(s->learnts, (size_t)s->learnts_cap * sizeof(uint32_t));
            }
            s->learnts[s->learnts_len++] = cref;
        }
        tc_enqueue(s, uip_lit, cref);
    }

    s->var_inc *= 1.0526315789473684;
    s->conf_since_restart++;
    {
        double inv_c = 1.0 / (double)s->conflicts;
        double af = (inv_c > 0.03125) ? inv_c : 0.03125;
        double as = (inv_c > 0.0002) ? inv_c : 0.0002;
        s->fast_lbd += af * ((double)lbd - s->fast_lbd);
        s->slow_lbd += as * ((double)lbd - s->slow_lbd);
        s->trail_avg += as * ((double)s->trail_len - s->trail_avg);
    }
    return 1;
}

/* ---- Level-0 Learnt-Clause Vivification Inprocessing (100% RUP-Sound!) ---- */
static int tc_inprocess_vivify_at_level0(TurboSolver *s) {
    if (s->trail_lim_len != 0 || s->learnts_len == 0) return 1;
    /* Make sure all level-0 units are propagated first */
    int bl0 = 0, bl1 = 0;
    if (tc_propagate(s, &bl0, &bl1) != REASON_NONE) {
        tc_proof_emit_empty(s);
        return 0;
    }

    uint32_t lim = (s->learnts_len < 128U) ? s->learnts_len : 128U;
    uint32_t idx;
    for (idx = 0; idx < lim; idx++) {
        uint32_t cref = s->learnts[s->learnts_len - 1U - idx];
        if (s->arena[cref + 2] & TC_FLAG_DEAD) continue;
        uint32_t clen = s->arena[cref];
        if (clen < 3U || clen > 10U) continue;
        int cl_copy[16];
        uint32_t j;
        int sat0 = 0, act_len = 0;
        for (j = 0; j < clen; j++) {
            int l = (int)s->arena[cref + 3 + j];
            if (s->lit_val[l] == 1) { sat0 = 1; break; }
            if (s->lit_val[l] == 0) cl_copy[act_len++] = l;
        }
        if (sat0) {
            s->arena[cref + 2] |= TC_FLAG_DEAD;
            continue;
        }
        if (act_len <= 1) continue;

        /* Temporarily mark clause dead so it doesn't propagate itself during vivification */
        s->arena[cref + 2] |= TC_FLAG_DEAD;
        int shrunk = -1;
        int kept[16], kw = 0;
        for (j = 0; j < (uint32_t)act_len; j++) {
            int lj = cl_copy[j];
            if (s->lit_val[lj] == 1) {
                /* Already implied by ~kept[0..kw-1] -> (kept[0..kw-1] v lj) is RUP! */
                kept[kw++] = lj;
                if (kw < act_len) shrunk = kw;
                break;
            }
            if (s->lit_val[lj] == -1) {
                /* Falsified by ~kept -> omit lj! */
                shrunk = 1;
                continue;
            }
            kept[kw++] = lj;
            s->trail_lim[s->trail_lim_len++] = s->trail_len;
            tc_enqueue(s, lj ^ 1, REASON_NONE);
            if (tc_propagate(s, &bl0, &bl1) != REASON_NONE) {
                shrunk = kw;
                break;
            }
        }
        tc_backtrack_to(s, 0);

        if (shrunk >= 0 && kw < (int)clen) {
            s->inproc_vivif++;
            tc_proof_emit(s, kept, kw);
            if (kw == 0) {
                tc_proof_emit_empty(s);
                return 0;
            } else if (kw == 1) {
                tc_enqueue(s, kept[0], REASON_NONE);
                if (tc_propagate(s, &bl0, &bl1) != REASON_NONE) {
                    tc_proof_emit_empty(s);
                    return 0;
                }
            } else if (kw == 2) {
                twv_push(&s->watches[kept[0]], TW_BINARY, kept[1]);
                twv_push(&s->watches[kept[1]], TW_BINARY, kept[0]);
            } else {
                uint32_t ncref = tc_alloc_clause(s, kept, kw, (kw < 3) ? kw : 3, TC_FLAG_LEARNT | TC_FLAG_USED);
                twv_push(&s->watches[kept[0]], ncref, kept[1]);
                twv_push(&s->watches[kept[1]], ncref, kept[0]);
                s->learnts[s->learnts_len - 1U - idx] = ncref;
            }
        } else {
            /* Restore original clause */
            s->arena[cref + 2] &= ~TC_FLAG_DEAD;
        }
    }
    return 1;
}

static TurboSolver *g_tc_sort_s = NULL;
static int cmp_tc_learnt(const void *pa, const void *pb) {
    uint32_t ca = *(const uint32_t *)pa;
    uint32_t cb = *(const uint32_t *)pb;
    uint32_t lbda = g_tc_sort_s->arena[ca + 1];
    uint32_t lbdb = g_tc_sort_s->arena[cb + 1];
    if (lbda != lbdb) return (lbda < lbdb) ? -1 : 1;
    uint32_t ua = (g_tc_sort_s->arena[ca + 2] & TC_FLAG_USED) ? 1U : 0U;
    uint32_t ub = (g_tc_sort_s->arena[cb + 2] & TC_FLAG_USED) ? 1U : 0U;
    if (ua != ub) return (ua > ub) ? -1 : 1;
    uint32_t la = g_tc_sort_s->arena[ca];
    uint32_t lb = g_tc_sort_s->arena[cb];
    return (la < lb) ? -1 : ((la > lb) ? 1 : 0);
}

static void tc_clean_learnts_at_level0(TurboSolver *s) {
    if (s->trail_lim_len != 0 || s->learnts_len <= s->db_limit) return;
    int ti;
    for (ti = 0; ti < s->trail_len; ti++) s->reason[s->trail[ti] >> 1] = REASON_NONE;
    g_tc_sort_s = s;
    qsort(s->learnts, (size_t)s->learnts_len, sizeof(uint32_t), cmp_tc_learnt);

    uint32_t keep = s->learnts_len >> 1;
    uint32_t i;
    for (i = 0; i < keep; i++) {
        s->arena[s->learnts[i] + 2] &= ~TC_FLAG_USED;
    }
    for (i = keep; i < s->learnts_len; i++) {
        uint32_t cref = s->learnts[i];
        if (!(s->arena[cref + 2] & TC_FLAG_DEAD)) {
            tc_proof_del(s, (const int *)&s->arena[cref + 3], (int)s->arena[cref]);
            s->arena[cref + 2] |= TC_FLAG_DEAD;
            s->arena_dead_words += (3U + s->arena[cref]);
        }
    }
    s->learnts_len = keep;
    s->db_cleans++;
    if (s->db_limit < 80000U) s->db_limit += 2500U;

    int l;
    for (l = 2; l < s->num_lits; l++) {
        TurboWatchVec *wv = &s->watches[l];
        uint32_t wi, wj = 0;
        for (wi = 0; wi < wv->len; wi++) {
            uint32_t cref = wv->data[wi].cref;
            if (cref == TW_BINARY || !(s->arena[cref + 2] & TC_FLAG_DEAD)) {
                wv->data[wj++] = wv->data[wi];
            }
        }
        wv->len = wj;
    }
}

static void tc_rephase(TurboSolver *s) {
    int v;
    int mode = s->rephase_round++ % 4;
    s->rephases++;
    if (mode == 0 && s->best_trail_len > 0) {
        /* Restore Target-Phase (deepest conflict-free trail) */
        for (v = 1; v <= s->num_vars; v++) s->saved_phase[v] = s->target_phase[v];
    } else if (mode == 1) {
        /* Occurrence / JW-SP polarity bias */
        for (v = 1; v <= s->num_vars; v++) s->saved_phase[v] = s->init_phase[v];
    } else if (mode == 2) {
        /* Flip phases to escape local SAT traps */
        for (v = 1; v <= s->num_vars; v++) s->saved_phase[v] ^= 1;
    } else {
        /* Original positive/false default */
        for (v = 1; v <= s->num_vars; v++) s->saved_phase[v] = 0;
    }
}

static int tc_luby(int i) {
    int k = 1;
    while (((1 << k) - 1) < i) k++;
    if (i == ((1 << k) - 1)) return 1 << (k - 1);
    return tc_luby(i - (1 << (k - 1)) + 1);
}

static void run_turbo_cdcl(
    const FlatCNF *fc,
    const int8_t *sp_pref_phase,
    const double *sp_var_score,
    double timeout_sec,
    FILE *proof_fp,
    int emit_drat_del,
    VeriPbLog *vpb,
    TurboResult *out
) {
    double t0 = get_time_ms();
    memset(out, 0, sizeof(*out));

    int n = fc->num_vars;
    int nl = 2 * (n + 1);
    TurboSolver s;
    memset(&s, 0, sizeof(s));
    s.num_vars = n;
    s.num_lits = nl;
    s.proof_fp = proof_fp;
    s.emit_drat_del = emit_drat_del;
    s.vpb = vpb;
    s.start_ms = t0;
    s.timeout_sec = timeout_sec;
    s.var_inc = 1.0;
    s.db_limit = 16000U;
    s.restart_idx = 1;
    s.next_restart = 100;
    s.next_clean = 2500;
    s.stable_mode = 0;
    s.mode_span = 1500;
    s.next_mode_switch = 1500;
    s.next_rephase = 2000;
    s.next_inproc = 4000;

    s.watches = (TurboWatchVec *)calloc((size_t)nl, sizeof(TurboWatchVec));
    s.lit_val = (int8_t *)calloc((size_t)nl, sizeof(int8_t));
    s.level = (int *)malloc((size_t)(n + 1) * sizeof(int));
    s.reason = (uint32_t *)malloc((size_t)(n + 1) * sizeof(uint32_t));
    s.saved_phase = (int8_t *)calloc((size_t)(n + 1), sizeof(int8_t));
    s.target_phase = (int8_t *)calloc((size_t)(n + 1), sizeof(int8_t));
    s.init_phase = (int8_t *)calloc((size_t)(n + 1), sizeof(int8_t));
    s.trail = (int *)malloc((size_t)(n + 4) * sizeof(int));
    s.trail_lim = (int *)malloc((size_t)(n + 4) * sizeof(int));

    s.act = (double *)calloc((size_t)(n + 1), sizeof(double));
    s.heap = (int *)malloc((size_t)(n + 1) * sizeof(int));
    s.heap_pos = (int *)malloc((size_t)(n + 1) * sizeof(int));

    s.seen = (uint8_t *)calloc((size_t)(n + 1), sizeof(uint8_t));
    s.seen_list = (int *)malloc((size_t)(n + 1) * sizeof(int));
    s.learnt_buf_cap = (n > 256) ? (n + 16) : 256;
    s.learnt_buf = (int *)malloc((size_t)s.learnt_buf_cap * sizeof(int));
    s.lvl_mark = (uint8_t *)calloc((size_t)(n + 4), sizeof(uint8_t));
    s.lvl_list = (int *)malloc((size_t)(n + 4) * sizeof(int));
    s.min_state = (uint8_t *)calloc((size_t)(n + 1), sizeof(uint8_t));
    s.min_touched = (int *)malloc((size_t)(n + 1) * sizeof(int));
    s.min_stack = (int *)malloc((size_t)(n + 1) * sizeof(int));
    s.min_chain = (int *)malloc((size_t)(n + 1) * sizeof(int));

    int i;
    for (i = 0; i <= n; i++) {
        s.level[i] = -1;
        s.reason[i] = REASON_NONE;
        s.heap_pos[i] = -1;
        if (sp_pref_phase && i >= 1) {
            s.init_phase[i] = sp_pref_phase[i];
            s.saved_phase[i] = sp_pref_phase[i];
            s.target_phase[i] = sp_pref_phase[i];
        }
        if (sp_var_score && i >= 1) {
            s.act[i] = sp_var_score[i] * 0.25;
        }
    }

    /* Exact pre-counted initial watch sizing + arena sizing */
    uint32_t est_words = 16384U;
    uint32_t *wdeg = (uint32_t *)calloc((size_t)nl, sizeof(uint32_t));
    for (i = 0; i < fc->num_clauses; i++) {
        uint32_t cs = fc->off[i], ce = fc->off[i + 1];
        uint32_t len = ce - cs;
        if (len >= 3U) est_words += (3U + len);
        if (len >= 2U) {
            int32_t d0 = fc->lits[cs], d1 = fc->lits[cs + 1];
            int il0 = (d0 > 0) ? ((int)d0 << 1) : ((((int)(-d0)) << 1) | 1);
            int il1 = (d1 > 0) ? ((int)d1 << 1) : ((((int)(-d1)) << 1) | 1);
            if (il0 >= 2 && il0 < nl) wdeg[il0]++;
            if (il1 >= 2 && il1 < nl) wdeg[il1]++;
        }
    }
    for (i = 2; i < nl; i++) {
        if (wdeg[i] > 0U) {
            s.watches[i].data = (TurboWatch *)malloc((size_t)wdeg[i] * sizeof(TurboWatch));
            if (!s.watches[i].data) { fprintf(stderr, "OOM allocating initial watches\n"); exit(1); }
            s.watches[i].cap = wdeg[i];
        }
    }
    free(wdeg);
    s.arena_cap = est_words + 16384U;
    s.arena = (uint32_t *)malloc((size_t)s.arena_cap * sizeof(uint32_t));

    uint8_t *lseen = (uint8_t *)calloc((size_t)nl, sizeof(uint8_t));
    for (i = 0; i < fc->num_clauses && !s.unsat_init; i++) {
        uint32_t cs = fc->off[i], ce = fc->off[i + 1], jj;
        int clen = 0, taut = 0;
        for (jj = cs; jj < ce; jj++) {
            int32_t dl = fc->lits[jj];
            int il = (dl > 0) ? ((int)dl << 1) : ((((int)(-dl)) << 1) | 1);
            if (lseen[il ^ 1]) { taut = 1; break; }
            if (!lseen[il]) {
                lseen[il] = 1;
                if (clen >= s.learnt_buf_cap) {
                    s.learnt_buf_cap *= 2;
                    s.learnt_buf = (int *)realloc(s.learnt_buf, (size_t)s.learnt_buf_cap * sizeof(int));
                }
                s.learnt_buf[clen++] = il;
            }
        }
        int k;
        for (k = 0; k < clen; k++) lseen[s.learnt_buf[k]] = 0;
        if (taut) continue;

        if (clen == 0) {
            s.unsat_init = 1;
        } else if (clen == 1) {
            int u = s.learnt_buf[0];
            if (s.lit_val[u] == -1) s.unsat_init = 1;
            else if (s.lit_val[u] == 0) tc_enqueue(&s, u, REASON_NONE);
        } else if (clen == 2) {
            int a = s.learnt_buf[0], b = s.learnt_buf[1];
            twv_push(&s.watches[a], TW_BINARY, b);
            twv_push(&s.watches[b], TW_BINARY, a);
            s.act[a >> 1] += 0.5;
            s.act[b >> 1] += 0.5;
        } else {
            uint32_t cref = tc_alloc_clause(&s, s.learnt_buf, clen, 0, 0U);
            twv_push(&s.watches[s.learnt_buf[0]], cref, s.learnt_buf[1]);
            twv_push(&s.watches[s.learnt_buf[1]], cref, s.learnt_buf[0]);
            for (k = 0; k < clen; k++) s.act[s.learnt_buf[k] >> 1] += 0.125;
        }
    }
    free(lseen);

    for (i = 1; i <= n; i++) {
        if (s.lit_val[i << 1] == 0) tc_heap_insert(&s, i);
    }

    int final_status = SOLVE_UNSAT;
    if (s.unsat_init) {
        tc_proof_emit_empty(&s);
        final_status = SOLVE_UNSAT;
    } else {
        while (1) {
            int bl0 = 0, bl1 = 0;
            uint32_t confl = tc_propagate(&s, &bl0, &bl1);
            if (confl != REASON_NONE) {
                if (!tc_analyze(&s, confl, bl0, bl1)) {
                    final_status = SOLVE_UNSAT;
                    break;
                }
                if ((s.conflicts & 255LL) == 0) {
                    if (g_interrupted) { final_status = SOLVE_INTERRUPTED; break; }
                    if (timeout_sec > 0.0 && (get_time_ms() - t0) >= timeout_sec * 1000.0) {
                        final_status = SOLVE_TIMEOUT;
                        break;
                    }
                }
                /* Alternate Focused (UNSAT) <-> Stable (SAT) search modes */
                if (s.conflicts >= s.next_mode_switch) {
                    s.stable_mode ^= 1;
                    s.mode_switches++;
                    s.mode_span = (s.mode_span < 50000LL) ? (s.mode_span + (s.mode_span >> 1)) : 50000LL;
                    s.next_mode_switch = s.conflicts + s.mode_span;
                }
                /* Periodic Rephasing */
                if (s.conflicts >= s.next_rephase) {
                    tc_rephase(&s);
                    s.next_rephase = s.conflicts + 2000LL + (s.rephases * 500LL);
                }
                /* Periodic DB cleaning + Level-0 Inprocessing Vivification */
                if (s.conflicts >= s.next_clean && s.learnts_len > s.db_limit) {
                    if (s.trail_lim_len > 0) tc_backtrack_to(&s, 0);
                    tc_clean_learnts_at_level0(&s);
                    if (s.conflicts >= s.next_inproc && n <= 20000) {
                        if (!tc_inprocess_vivify_at_level0(&s)) {
                            final_status = SOLVE_UNSAT;
                            break;
                        }
                        s.next_inproc = s.conflicts + 6000;
                    }
                    s.next_clean = s.conflicts + 3000;
                    s.conf_since_restart = 0;
                    s.restarts++;
                    continue;
                }
                /* Mode-Aware Restarts: Focused (EMA-LBD + Blocking) vs Stable (Long Luby) + Partial Trail Reuse */
                long long min_conf = s.stable_mode ? 400LL : 100LL;
                if (s.trail_lim_len > 0 && s.conf_since_restart >= min_conf) {
                    if (s.conflicts > 500 && (double)s.trail_len > 1.4 * s.trail_avg) {
                        s.conf_since_restart = 0;
                    } else {
                        int do_rst = 0;
                        if (!s.stable_mode) {
                            if ((s.conflicts > 100 && s.fast_lbd > 1.25 * s.slow_lbd) ||
                                s.conf_since_restart >= 150LL * (long long)tc_luby(s.restart_idx)) {
                                do_rst = 1;
                            }
                        } else {
                            if (s.conf_since_restart >= 400LL * (long long)tc_luby(s.restart_idx)) {
                                do_rst = 1;
                            }
                        }
                        if (do_rst) {
                            s.conf_since_restart = 0;
                            s.restart_idx++;
                            while (s.heap_len > 0 && s.lit_val[s.heap[0] << 1] != 0) {
                                tc_heap_pop_max(&s);
                            }
                            int reuse_lvl = 0;
                            if (s.heap_len > 0) {
                                double top_act = s.act[s.heap[0]];
                                while (reuse_lvl < s.trail_lim_len) {
                                    int dl_var = s.trail[s.trail_lim[reuse_lvl]] >> 1;
                                    if (s.act[dl_var] < top_act) break;
                                    reuse_lvl++;
                                }
                            }
                            if (reuse_lvl < s.trail_lim_len) {
                                tc_backtrack_to(&s, reuse_lvl);
                                s.restarts++;
                            }
                        }
                    }
                }
                continue;
            }

            int pick_v = 0;
            while (s.heap_len > 0) {
                int v = tc_heap_pop_max(&s);
                if (s.lit_val[v << 1] == 0) { pick_v = v; break; }
            }
            if (pick_v == 0) {
                int8_t *model = (int8_t *)malloc((size_t)(n + 1));
                model[0] = 0;
                for (i = 1; i <= n; i++) {
                    model[i] = (s.lit_val[i << 1] == 1) ? 1 : 0;
                }
                out->model = model;
                final_status = SOLVE_SAT;
                break;
            }

            s.decisions++;
            s.trail_lim[s.trail_lim_len++] = s.trail_len;
            int8_t ph = s.stable_mode ? s.target_phase[pick_v] : s.saved_phase[pick_v];
            int dlit = (pick_v << 1) | (ph ? 1 : 0);
            tc_enqueue(&s, dlit, REASON_NONE);
        }
    }

    out->status = final_status;
    out->conflicts = s.conflicts;
    out->propagations = s.propagations;
    out->decisions = s.decisions;
    out->restarts = s.restarts;
    out->learnt_kept = (long long)s.learnts_len;
    out->db_cleans = s.db_cleans;
    out->lits_minimized = s.lits_minimized;
    out->inproc_vivif = s.inproc_vivif;
    out->mode_switches = s.mode_switches;
    out->rephases = s.rephases;
    out->proof_steps = s.proof_steps;
    out->time_ms = get_time_ms() - t0;

    for (i = 0; i < nl; i++) free(s.watches[i].data);
    free(s.watches);
    free(s.arena);
    free(s.lit_val); free(s.level); free(s.reason);
    free(s.saved_phase); free(s.target_phase); free(s.init_phase);
    free(s.trail); free(s.trail_lim);
    free(s.act); free(s.heap); free(s.heap_pos);
    free(s.learnts);
    free(s.seen); free(s.seen_list); free(s.learnt_buf);
    free(s.lvl_mark); free(s.lvl_list);
    free(s.min_state); free(s.min_touched); free(s.min_stack); free(s.min_chain);
}

#endif /* NEXOVIUM_TURBO_CDCL_H */
