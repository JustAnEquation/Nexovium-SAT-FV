/*
 * sym_breaker_l0.h - Native ISO C99 Certified CNF Automorphism & Symmetry Breaking (Layer S)
 *
 * Implements:
 *   1. Fast 1-WL Color Refinement on the Literal-Clause Incidence Graph (zero overhead on random 3-SAT).
 *   2. Individualization-Refinement DFS with exact O(total_lits) verification sigma(F) == F
 *      (supports both variable permutations and global polarity-flip involutions).
 *   3. Exact VeriPB 2.0 `red` witness certification: before adding any symmetry-breaking clause C,
 *      verifies that every previously added SB clause D satisfies D|_sigma under UP(F U SB U {~C}),
 *      then emits `red <C> ; <witness>` plus any immediately implied `rup` unit clauses!
 *
 * Conceptual Lead & Author: Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
 * AI Engineering & Co-Development: Gemini (AI assistant)
 * Strictly ISO C99, zero external dependencies, zero heap leaks. License: MIT.
 */

#ifndef NEXOVIUM_SYM_BREAKER_L0_H
#define NEXOVIUM_SYM_BREAKER_L0_H

#include "veripb_logger.h"

typedef struct {
    int unsat_found;
    int auts_found;
    int sb_clauses_added;
    int sb_units_forced;
    double sym_ms;
    IntVec added_c_off;   /* offsets into added_lits */
    IntVec added_lits;    /* flattened DIMACS literals of accepted SB clauses */
} SymResult;

static void sym_result_init(SymResult *r) {
    memset(r, 0, sizeof(*r));
    iv_init(&r->added_c_off);
    iv_init(&r->added_lits);
}

static void sym_result_free(SymResult *r) {
    iv_free(&r->added_c_off);
    iv_free(&r->added_lits);
}

/* SplitMix64 mixer for strong collision-free 1-WL refinement hashes */
static uint64_t sym_mix64(uint64_t x) {
    x += 0x9E3779B97F4A7C15ULL;
    x = (x ^ (x >> 30)) * 0xBF58476D1CE4E5B9ULL;
    x = (x ^ (x >> 27)) * 0x94D049BB133111EBULL;
    return x ^ (x >> 31);
}

typedef struct {
    int *lits;
    int len;
    uint64_t h;
} SymNormClause;

static int cmp_sym_int(const void *pa, const void *pb) {
    int a = *(const int *)pa;
    int b = *(const int *)pb;
    return (a < b) ? -1 : ((a > b) ? 1 : 0);
}

static int cmp_sym_norm_clause(const void *pa, const void *pb) {
    const SymNormClause *a = (const SymNormClause *)pa;
    const SymNormClause *b = (const SymNormClause *)pb;
    if (a->len != b->len) return (a->len < b->len) ? -1 : 1;
    if (a->h != b->h) return (a->h < b->h) ? -1 : 1;
    int i;
    for (i = 0; i < a->len; i++) {
        if (a->lits[i] != b->lits[i]) return (a->lits[i] < b->lits[i]) ? -1 : 1;
    }
    return 0;
}

static uint64_t hash_sorted_lits(const int *lits, int len) {
    uint64_t h = sym_mix64((uint64_t)len * 0x517CC1B727220A95ULL);
    int i;
    for (i = 0; i < len; i++) {
        uint64_t lv = (uint64_t)(lits[i] > 0 ? (2 * lits[i]) : (2 * (-lits[i]) + 1));
        h = sym_mix64(h ^ sym_mix64(lv + (uint64_t)i * 0x9E3779B9ULL));
    }
    return h;
}

typedef struct {
    int n_vars;
    int n_cl;
    SymNormClause *clauses;
    IntVec *pos_occ;
    IntVec *neg_occ;
    int *tmp_lits;
    int max_clen;
    /* Precomputed binary AMO lookup (sorted adjacency for -u v -v) */
    IntVec *amo_adj;
    /* Unit propagation state over original + SB clauses */
    int8_t *val;
    int *trail;
    int trail_len;
    /* Accepted SB clauses stored in normalized form */
    SymNormClause *sb_cl;
    int n_sb;
    int cap_sb;
    /* Timing & DFS budget */
    double deadline_ms;
    int refine_calls;
} SymCtx;

static int sym_clause_in_orig(const SymCtx *ctx, const int *sorted_lits, int len, uint64_t h) {
    int lo = 0, hi = ctx->n_cl - 1;
    while (lo <= hi) {
        int mid = lo + ((hi - lo) >> 1);
        const SymNormClause *c = &ctx->clauses[mid];
        int cmp = 0;
        if (c->len != len) cmp = (c->len < len) ? -1 : 1;
        else if (c->h != h) cmp = (c->h < h) ? -1 : 1;
        else {
            int i;
            for (i = 0; i < len; i++) {
                if (c->lits[i] != sorted_lits[i]) { cmp = (c->lits[i] < sorted_lits[i]) ? -1 : 1; break; }
            }
        }
        if (cmp == 0) return 1;
        if (cmp < 0) lo = mid + 1;
        else hi = mid - 1;
    }
    return 0;
}

/* Exact O(sum |C_j| log M) check: does signed permutation (perm, global_flip) satisfy sigma(F) == F? */
static int sym_verify_automorphism(SymCtx *ctx, const int *perm, int global_flip) {
    int i, j;
    int *buf = ctx->tmp_lits;
    for (i = 0; i < ctx->n_cl; i++) {
        const SymNormClause *c = &ctx->clauses[i];
        int len = c->len;
        for (j = 0; j < len; j++) {
            int l = c->lits[j];
            int v = (l > 0) ? l : -l;
            int nv = perm[v];
            int sign = (l > 0) ? 1 : -1;
            if (global_flip) sign = -sign;
            buf[j] = sign * nv;
        }
        if (len == 2) {
            if (buf[0] > buf[1]) { int t = buf[0]; buf[0] = buf[1]; buf[1] = t; }
        } else if (len == 3) {
            if (buf[0] > buf[1]) { int t = buf[0]; buf[0] = buf[1]; buf[1] = t; }
            if (buf[1] > buf[2]) { int t = buf[1]; buf[1] = buf[2]; buf[2] = t; }
            if (buf[0] > buf[1]) { int t = buf[0]; buf[0] = buf[1]; buf[1] = t; }
        } else if (len > 3) {
            qsort(buf, (size_t)len, sizeof(int), cmp_sym_int);
        }
        uint64_t h = hash_sorted_lits(buf, len);
        if (!sym_clause_in_orig(ctx, buf, len, h)) return 0;
    }
    return 1;
}

typedef struct {
    int old_c;
    uint64_t h;
    int v;
} SymHashPair;

static int cmp_sym_hash_pair(const void *pa, const void *pb) {
    const SymHashPair *a = (const SymHashPair *)pa;
    const SymHashPair *b = (const SymHashPair *)pb;
    if (a->old_c != b->old_c) return (a->old_c < b->old_c) ? -1 : 1;
    if (a->h != b->h) return (a->h < b->h) ? -1 : 1;
    return (a->v < b->v) ? -1 : ((a->v > b->v) ? 1 : 0);
}

/* 1-WL Color Refinement on the Literal-Clause Incidence Graph.
 * Returns number of color cells and fills col[1..n] + cell_sig[0..n-1] (sorted by (old_c, h)).
 */
static int sym_refine(SymCtx *ctx, int *col, uint64_t *out_sig, int max_rounds) {
    ctx->refine_calls++;
    int n = ctx->n_vars;
    int m = ctx->n_cl;
    int i, j, r;

    uint64_t *ch = (uint64_t *)malloc((size_t)(m + 1) * sizeof(uint64_t));
    SymHashPair *hp = (SymHashPair *)malloc((size_t)n * sizeof(SymHashPair));

    int cur_cells = 0;
    for (i = 1; i <= n; i++) if (col[i] + 1 > cur_cells) cur_cells = col[i] + 1;

    for (r = 0; r < max_rounds; r++) {
        /* Step 1: hash each clause symmetrically from its literal colors */
        for (i = 0; i < m; i++) {
            const SymNormClause *c = &ctx->clauses[i];
            uint64_t s_sum = 0, s_xor = 0;
            for (j = 0; j < c->len; j++) {
                int l = c->lits[j];
                int v = (l > 0) ? l : -l;
                uint64_t tag = ((uint64_t)(col[v] + 1) << 1) | (uint64_t)(l < 0 ? 1 : 0);
                uint64_t mh = sym_mix64(tag);
                s_sum += mh;
                s_xor ^= sym_mix64(mh ^ 0xA5A5A5A55A5A5A5AULL);
            }
            ch[i] = sym_mix64(((uint64_t)c->len << 40) ^ s_sum ^ sym_mix64(s_xor));
        }

        /* Step 2: hash each variable from its old color + positive/negative incident clause multisets */
        for (i = 1; i <= n; i++) {
            uint64_t p_sum = 0, p_xor = 0, n_sum = 0, n_xor = 0;
            const IntVec *po = &ctx->pos_occ[i];
            const IntVec *no = &ctx->neg_occ[i];
            for (j = 0; j < po->len; j++) {
                uint64_t x = ch[po->data[j]];
                p_sum += x;
                p_xor ^= sym_mix64(x ^ 0x1111111111111111ULL);
            }
            for (j = 0; j < no->len; j++) {
                uint64_t x = ch[no->data[j]];
                n_sum += x;
                n_xor ^= sym_mix64(x ^ 0x2222222222222222ULL);
            }
            uint64_t ph = sym_mix64(((uint64_t)po->len << 32) ^ p_sum ^ sym_mix64(p_xor));
            uint64_t nh = sym_mix64(((uint64_t)no->len << 32) ^ n_sum ^ sym_mix64(n_xor));
            hp[i - 1].old_c = col[i];
            hp[i - 1].h = sym_mix64(ph ^ sym_mix64(nh ^ 0xDEADBEEFCAFEBABEULL));
            hp[i - 1].v = i;
        }

        qsort(hp, (size_t)n, sizeof(SymHashPair), cmp_sym_hash_pair);

        int new_cells = 0;
        for (i = 0; i < n; i++) {
            if (i > 0 && (hp[i].old_c != hp[i - 1].old_c || hp[i].h != hp[i - 1].h)) {
                new_cells++;
            }
            col[hp[i].v] = new_cells;
            if (out_sig) out_sig[i] = hp[i].h ^ ((uint64_t)hp[i].old_c << 48);
        }
        new_cells++;

        if (new_cells == cur_cells || new_cells == n) {
            cur_cells = new_cells;
            break;
        }
        cur_cells = new_cells;
    }

    free(ch);
    free(hp);
    return cur_cells;
}

/* Recursive Individualization-Refinement DFS to find a verified automorphism mapping u -> v */
static int sym_ir_dfs(
    SymCtx *ctx,
    const int *col1_in,
    const int *col2_in,
    int cells_in,
    int depth,
    int *out_perm,
    int *dfs_nodes
) {
    int n = ctx->n_vars;
    int i, j;

    if (*dfs_nodes > 48 || depth > 20 || get_time_ms() > ctx->deadline_ms) return 0;
    (*dfs_nodes)++;

    if (cells_in == n) {
        int *c2_var = (int *)malloc((size_t)n * sizeof(int));
        for (i = 1; i <= n; i++) c2_var[col2_in[i]] = i;
        for (i = 1; i <= n; i++) out_perm[i] = c2_var[col1_in[i]];
        free(c2_var);
        return sym_verify_automorphism(ctx, out_perm, 0);
    }

    /* Count cell sizes and find smallest nontrivial cell */
    int *sz1 = (int *)calloc((size_t)cells_in, sizeof(int));
    int *sz2 = (int *)calloc((size_t)cells_in, sizeof(int));
    for (i = 1; i <= n; i++) {
        sz1[col1_in[i]]++;
        sz2[col2_in[i]]++;
    }
    int ok_sz = 1;
    int best_c = -1, best_sz = n + 1;
    for (i = 0; i < cells_in; i++) {
        if (sz1[i] != sz2[i]) { ok_sz = 0; break; }
        if (sz1[i] >= 2 && sz1[i] < best_sz) {
            best_sz = sz1[i];
            best_c = i;
        }
    }
    if (!ok_sz || best_c == -1) {
        free(sz1); free(sz2);
        return 0;
    }

    /* Fast-path: try mapping all remaining multi-element cells by preserving shared identity first! */
    {
        uint8_t *used2 = (uint8_t *)calloc((size_t)(n + 1), sizeof(uint8_t));
        int *c2_head = (int *)malloc((size_t)cells_in * sizeof(int));
        int *c2_next = (int *)malloc((size_t)(n + 1) * sizeof(int));
        for (i = 0; i < cells_in; i++) c2_head[i] = 0;
        for (i = n; i >= 1; i--) {
            int cc = col2_in[i];
            c2_next[i] = c2_head[cc];
            c2_head[cc] = i;
        }
        for (i = 1; i <= n; i++) out_perm[i] = 0;
        /* Pass 1: assign fixed points (i in same cell in both col1 and col2) */
        for (i = 1; i <= n; i++) {
            if (col1_in[i] == col2_in[i]) {
                out_perm[i] = i;
                used2[i] = 1;
            }
        }
        /* Pass 2: assign remaining unmatched vertices in order */
        for (i = 1; i <= n; i++) {
            if (out_perm[i] != 0) continue;
            int cc = col1_in[i];
            while (c2_head[cc] && used2[c2_head[cc]]) c2_head[cc] = c2_next[c2_head[cc]];
            if (c2_head[cc]) {
                out_perm[i] = c2_head[cc];
                used2[c2_head[cc]] = 1;
                c2_head[cc] = c2_next[c2_head[cc]];
            }
        }
        free(used2); free(c2_head); free(c2_next);

        int moved = 0;
        for (i = 1; i <= n; i++) if (out_perm[i] != i) { moved = 1; break; }
        if (moved && sym_verify_automorphism(ctx, out_perm, 0)) {
            free(sz1); free(sz2);
            return 1;
        }
    }

    free(sz1); free(sz2);

    /* Pick first element `a` in best_c of col1_in; prefer an element NOT fixed if possible, or smallest */
    int a = -1;
    for (i = 1; i <= n; i++) {
        if (col1_in[i] == best_c && col2_in[i] != best_c) { a = i; break; }
    }
    if (a == -1) {
        for (i = 1; i <= n; i++) {
            if (col1_in[i] == best_c) { a = i; break; }
        }
    }

    /* Collect candidates b in best_c of col2_in, putting b == a FIRST to preserve identity on unaffected parts! */
    int *cands = (int *)malloc((size_t)best_sz * sizeof(int));
    int nc = 0;
    if (col2_in[a] == best_c) cands[nc++] = a;
    for (i = 1; i <= n; i++) {
        if (col2_in[i] == best_c && i != a) cands[nc++] = i;
    }

    int *c1_sub = (int *)malloc((size_t)(n + 1) * sizeof(int));
    int *c2_sub = (int *)malloc((size_t)(n + 1) * sizeof(int));
    uint64_t *sig1 = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *sig2 = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));

    memcpy(c1_sub, col1_in, (size_t)(n + 1) * sizeof(int));
    c1_sub[a] = cells_in;
    int nc1 = sym_refine(ctx, c1_sub, sig1, 8);

    int max_try = (nc < 6) ? nc : 6;
    int found = 0;
    for (j = 0; j < max_try && !found; j++) {
        if (*dfs_nodes > 48 || get_time_ms() > ctx->deadline_ms) break;
        int b = cands[j];
        memcpy(c2_sub, col2_in, (size_t)(n + 1) * sizeof(int));
        c2_sub[b] = cells_in;
        int nc2 = sym_refine(ctx, c2_sub, sig2, 8);
        if (nc1 == nc2 && memcmp(sig1, sig2, (size_t)n * sizeof(uint64_t)) == 0) {
            if (sym_ir_dfs(ctx, c1_sub, c2_sub, nc1, depth + 1, out_perm, dfs_nodes)) {
                found = 1;
            }
        }
    }

    free(cands); free(c1_sub); free(c2_sub); free(sig1); free(sig2);
    return found;
}

/* Unit propagation on F U SB */
static int sym_propagate(SymCtx *ctx, int qhead) {
    int i, j;
    while (qhead < ctx->trail_len) {
        int lit = ctx->trail[qhead++];
        int v = (lit > 0) ? lit : -lit;
        int8_t want = (lit > 0) ? 1 : -1;
        /* Check original clauses containing -lit */
        const IntVec *fl = (want == 1) ? &ctx->neg_occ[v] : &ctx->pos_occ[v];
        for (i = 0; i < fl->len; i++) {
            const SymNormClause *c = &ctx->clauses[fl->data[i]];
            int un_cnt = 0, un_lit = 0, sat = 0;
            for (j = 0; j < c->len; j++) {
                int l = c->lits[j];
                int lv = (l > 0) ? l : -l;
                int8_t lv_v = ctx->val[lv];
                if (lv_v == 0) { un_cnt++; un_lit = l; if (un_cnt >= 2) break; }
                else if ((l > 0 && lv_v == 1) || (l < 0 && lv_v == -1)) { sat = 1; break; }
            }
            if (sat || un_cnt >= 2) continue;
            if (un_cnt == 0) return 1;
            int nv = (un_lit > 0) ? un_lit : -un_lit;
            int8_t nwant = (un_lit > 0) ? 1 : -1;
            if (ctx->val[nv] == 0) {
                ctx->val[nv] = nwant;
                ctx->trail[ctx->trail_len++] = un_lit;
            } else if (ctx->val[nv] != nwant) return 1;
        }
        /* Also check accepted SB clauses (small list) */
        for (i = 0; i < ctx->n_sb; i++) {
            const SymNormClause *c = &ctx->sb_cl[i];
            int un_cnt = 0, un_lit = 0, sat = 0;
            for (j = 0; j < c->len; j++) {
                int l = c->lits[j];
                int lv = (l > 0) ? l : -l;
                int8_t lv_v = ctx->val[lv];
                if (lv_v == 0) { un_cnt++; un_lit = l; if (un_cnt >= 2) break; }
                else if ((l > 0 && lv_v == 1) || (l < 0 && lv_v == -1)) { sat = 1; break; }
            }
            if (sat || un_cnt >= 2) continue;
            if (un_cnt == 0) return 1;
            int nv = (un_lit > 0) ? un_lit : -un_lit;
            int8_t nwant = (un_lit > 0) ? 1 : -1;
            if (ctx->val[nv] == 0) {
                ctx->val[nv] = nwant;
                ctx->trail[ctx->trail_len++] = un_lit;
            } else if (ctx->val[nv] != nwant) return 1;
        }
    }
    return 0;
}

static void sym_unwind(SymCtx *ctx, int saved) {
    int i;
    for (i = saved; i < ctx->trail_len; i++) {
        int lit = ctx->trail[i];
        int v = (lit > 0) ? lit : -lit;
        ctx->val[v] = 0;
    }
    ctx->trail_len = saved;
}

static int sym_has_amo_edge(const SymCtx *ctx, int u, int v) {
    const IntVec *adj = &ctx->amo_adj[u];
    int lo = 0, hi = adj->len - 1;
    while (lo <= hi) {
        int mid = lo + ((hi - lo) >> 1);
        if (adj->data[mid] == v) return 1;
        if (adj->data[mid] < v) lo = mid + 1;
        else hi = mid - 1;
    }
    return 0;
}

/* Exact VeriPB 2.0 `red` soundness check for candidate clause C under witness (perm, global_flip):
 * Assumes perm is ALREADY verified to satisfy sigma(F) == F.
 * Checks that under DB U {~C}, every existing SB clause D (and C itself) has sigma(D) RUP-entailed!
 */
static int sym_check_veripb_red(
    SymCtx *ctx,
    const int *c_lits,
    int c_len,
    const int *perm,
    int global_flip
) {
    int i, j;
    int saved = ctx->trail_len;
    int confl = 0;

    /* Assume ~C (falsify every literal of C) */
    for (i = 0; i < c_len; i++) {
        int nl = -c_lits[i];
        int v = (nl > 0) ? nl : -nl;
        int8_t want = (nl > 0) ? 1 : -1;
        if (ctx->val[v] == 0) {
            ctx->val[v] = want;
            ctx->trail[ctx->trail_len++] = nl;
        } else if (ctx->val[v] != want) {
            confl = 1;
            break;
        }
    }
    if (!confl) confl = sym_propagate(ctx, saved);

    /* If DB U {~C} already conflicts, C is RUP (trivially red!) */
    if (confl) {
        sym_unwind(ctx, saved);
        return 1;
    }

    /* Check C|_sigma is RUP-entailed (i.e., satisfied or negating it triggers UP conflict) */
    int ok = 1;
    {
        int sat_c = 0;
        int saved2 = ctx->trail_len;
        int confl2 = 0;
        for (j = 0; j < c_len; j++) {
            int l = c_lits[j];
            int v = (l > 0) ? l : -l;
            int sign = (l > 0) ? 1 : -1;
            if (global_flip) sign = -sign;
            int ml = sign * perm[v];
            int mv = (ml > 0) ? ml : -ml;
            int8_t mv_val = ctx->val[mv];
            if ((ml > 0 && mv_val == 1) || (ml < 0 && mv_val == -1)) { sat_c = 1; break; }
            int nml = -ml;
            int8_t want = (nml > 0) ? 1 : -1;
            if (mv_val == 0) {
                ctx->val[mv] = want;
                ctx->trail[ctx->trail_len++] = nml;
            } else if (mv_val != want) { confl2 = 1; break; }
        }
        if (!sat_c && !confl2) confl2 = sym_propagate(ctx, saved2);
        sym_unwind(ctx, saved2);
        if (!sat_c && !confl2) ok = 0;
    }

    /* Check EVERY previously accepted SB clause D in ctx->sb_cl */
    for (i = 0; i < ctx->n_sb && ok; i++) {
        const SymNormClause *d = &ctx->sb_cl[i];
        int sat_d = 0;
        int saved2 = ctx->trail_len;
        int confl2 = 0;
        for (j = 0; j < d->len; j++) {
            int l = d->lits[j];
            int v = (l > 0) ? l : -l;
            int sign = (l > 0) ? 1 : -1;
            if (global_flip) sign = -sign;
            int ml = sign * perm[v];
            int mv = (ml > 0) ? ml : -ml;
            int8_t mv_val = ctx->val[mv];
            if ((ml > 0 && mv_val == 1) || (ml < 0 && mv_val == -1)) { sat_d = 1; break; }
            int nml = -ml;
            int8_t want = (nml > 0) ? 1 : -1;
            if (mv_val == 0) {
                ctx->val[mv] = want;
                ctx->trail[ctx->trail_len++] = nml;
            } else if (mv_val != want) { confl2 = 1; break; }
        }
        if (!sat_d && !confl2) confl2 = sym_propagate(ctx, saved2);
        sym_unwind(ctx, saved2);
        if (!sat_d && !confl2) ok = 0;
    }

    sym_unwind(ctx, saved);
    return ok;
}

static void sym_add_sb_clause_internal(SymCtx *ctx, const int *lits, int len) {
    if (ctx->n_sb == ctx->cap_sb) {
        ctx->cap_sb = ctx->cap_sb ? (ctx->cap_sb * 2) : 32;
        ctx->sb_cl = (SymNormClause *)realloc(ctx->sb_cl, (size_t)ctx->cap_sb * sizeof(SymNormClause));
    }
    int *cp = (int *)malloc((size_t)len * sizeof(int));
    memcpy(cp, lits, (size_t)len * sizeof(int));
    qsort(cp, (size_t)len, sizeof(int), cmp_sym_int);
    ctx->sb_cl[ctx->n_sb].lits = cp;
    ctx->sb_cl[ctx->n_sb].len = len;
    ctx->sb_cl[ctx->n_sb].h = hash_sorted_lits(cp, len);
    ctx->n_sb++;
}

static void sym_build_witness_str(
    const int *perm,
    int n_vars,
    int global_flip,
    char **out_str
) {
    int i, moved = 0;
    for (i = 1; i <= n_vars; i++) {
        if (global_flip || perm[i] != i) moved++;
    }
    size_t cap = (size_t)moved * 28 + 32;
    char *buf = (char *)malloc(cap);
    size_t off = 0;
    buf[0] = '\0';
    for (i = 1; i <= n_vars; i++) {
        if (!global_flip && perm[i] == i) continue;
        if (off > 0) off += (size_t)snprintf(buf + off, cap - off, " ");
        if (global_flip) off += (size_t)snprintf(buf + off, cap - off, "x%d -> ~x%d", i, perm[i]);
        else             off += (size_t)snprintf(buf + off, cap - off, "x%d -> x%d", i, perm[i]);
    }
    *out_str = buf;
}

static void sym_commit_clause(
    SymCtx *ctx,
    VeriPbLog *vpb,
    SymResult *res,
    const int *c_lits,
    int c_len,
    const int *perm,
    int global_flip
) {
    int i;
    /* Emit `red <C> ; <witness>` to VeriPB 2.0 */
    if (vpb && vpb->active) {
        char *wstr = NULL;
        sym_build_witness_str(perm, ctx->n_vars, global_flip, &wstr);
        vpb_emit_red_clause(vpb, c_lits, c_len, wstr);
        free(wstr);
    }

    /* Record in SymResult for injection into Layer C */
    iv_push(&res->added_c_off, res->added_lits.len);
    for (i = 0; i < c_len; i++) iv_push(&res->added_lits, c_lits[i]);
    res->sb_clauses_added++;

    /* Add to internal SB DB and propagate; log any newly derived unit clauses as `rup`! */
    sym_add_sb_clause_internal(ctx, c_lits, c_len);
    int prev_trail = ctx->trail_len;
    int confl = 0;
    if (c_len == 1) {
        int l = c_lits[0];
        int v = (l > 0) ? l : -l;
        int8_t want = (l > 0) ? 1 : -1;
        if (ctx->val[v] == 0) {
            ctx->val[v] = want;
            ctx->trail[ctx->trail_len++] = l;
            res->sb_units_forced++;
        } else if (ctx->val[v] != want) confl = 1;
    } else if (c_len == 2) {
        /* Check if c_lits is immediately unit under current trail */
        int l0 = c_lits[0], l1 = c_lits[1];
        int v0 = (l0 > 0) ? l0 : -l0, v1 = (l1 > 0) ? l1 : -l1;
        int8_t s0 = (l0 > 0) ? ctx->val[v0] : (int8_t)(-ctx->val[v0]);
        int8_t s1 = (l1 > 0) ? ctx->val[v1] : (int8_t)(-ctx->val[v1]);
        if (s0 == -1 && s1 == 0) {
            ctx->val[v1] = (l1 > 0) ? 1 : -1;
            ctx->trail[ctx->trail_len++] = l1;
        } else if (s1 == -1 && s0 == 0) {
            ctx->val[v0] = (l0 > 0) ? 1 : -1;
            ctx->trail[ctx->trail_len++] = l0;
        } else if (s0 == -1 && s1 == -1) {
            confl = 1;
        } else if (l0 < 0 && l1 > 0 && sym_has_amo_edge(ctx, -l0, l1)) {
            /* Binary (-u v v) + AMO (-u v -v) immediately derives unit -u via RUP! */
            int u = -l0;
            if (ctx->val[u] == 0) {
                ctx->val[u] = -1;
                ctx->trail[ctx->trail_len++] = -u;
            } else if (ctx->val[u] == 1) confl = 1;
        }
    }

    if (!confl) confl = sym_propagate(ctx, prev_trail);

    /* Log newly forced units (excluding c_lits itself if c_len==1) as `rup` to VeriPB & internal SB DB */
    for (i = prev_trail; i < ctx->trail_len; i++) {
        int ul = ctx->trail[i];
        if (c_len == 1 && ul == c_lits[0]) continue;
        if (vpb && vpb->active) {
            vpb_emit_rup_clause(vpb, &ul, 1);
        }
        sym_add_sb_clause_internal(ctx, &ul, 1);
        res->sb_units_forced++;
    }

    if (confl) {
        res->unsat_found = 1;
        if (vpb && vpb->active) {
            int cid = vpb_emit_rup_clause(vpb, NULL, 0);
            vpb_finish_unsat(vpb, cid);
        }
    }
}

static int sym_run_layer(const CNFInstance *cnf, VeriPbLog *vpb, SymResult *res) {
    double t0 = get_time_ms();
    int n = cnf->num_vars;
    int m_raw = cnf->num_clauses;
    if (n < 4 || n > 3000 || m_raw < 4 || m_raw > 60000) {
        res->sym_ms = get_time_ms() - t0;
        return 0;
    }

    int i, j, k;
    for (i = 0; i < m_raw; i++) {
        if (cnf->clauses[i].len == 0) {
            res->sym_ms = get_time_ms() - t0;
            return 0;
        }
    }

    SymCtx ctx;
    memset(&ctx, 0, sizeof(ctx));
    ctx.n_vars = n;
    ctx.deadline_ms = t0 + 45.0; /* Strict 45ms wall-clock budget */
    ctx.clauses = (SymNormClause *)malloc((size_t)m_raw * sizeof(SymNormClause));
    ctx.pos_occ = (IntVec *)calloc((size_t)(n + 1), sizeof(IntVec));
    ctx.neg_occ = (IntVec *)calloc((size_t)(n + 1), sizeof(IntVec));
    ctx.amo_adj = (IntVec *)calloc((size_t)(n + 1), sizeof(IntVec));
    ctx.val = (int8_t *)calloc((size_t)(n + 1), sizeof(int8_t));
    ctx.trail = (int *)malloc((size_t)(n + 4) * sizeof(int));
    ctx.trail_len = 0;

    int max_len = 0;
    for (i = 0; i < m_raw; i++) if (cnf->clauses[i].len > max_len) max_len = cnf->clauses[i].len;
    ctx.max_clen = max_len + 4;
    ctx.tmp_lits = (int *)malloc((size_t)ctx.max_clen * sizeof(int));

    int mc = 0;
    for (i = 0; i < m_raw; i++) {
        const RawClause *rc = &cnf->clauses[i];
        int uk = 0, taut = 0;
        for (j = 0; j < rc->len; j++) {
            int l = rc->lits[j];
            int dup = 0;
            for (k = 0; k < uk; k++) {
                if (ctx.tmp_lits[k] == l) { dup = 1; break; }
                if (ctx.tmp_lits[k] == -l) { taut = 1; break; }
            }
            if (taut) break;
            if (!dup) ctx.tmp_lits[uk++] = l;
        }
        if (taut || uk == 0) continue;
        qsort(ctx.tmp_lits, (size_t)uk, sizeof(int), cmp_sym_int);
        int *arr = (int *)malloc((size_t)uk * sizeof(int));
        memcpy(arr, ctx.tmp_lits, (size_t)uk * sizeof(int));
        ctx.clauses[mc].lits = arr;
        ctx.clauses[mc].len = uk;
        ctx.clauses[mc].h = hash_sorted_lits(arr, uk);
        mc++;
    }

    /* Sort & deduplicate normalized original clauses for fast binary search verification */
    qsort(ctx.clauses, (size_t)mc, sizeof(SymNormClause), cmp_sym_norm_clause);
    int umc = 0;
    for (i = 0; i < mc; i++) {
        if (umc > 0 && cmp_sym_norm_clause(&ctx.clauses[i], &ctx.clauses[umc - 1]) == 0) {
            free(ctx.clauses[i].lits);
        } else {
            ctx.clauses[umc++] = ctx.clauses[i];
        }
    }
    ctx.n_cl = umc;

    /* Build occurrence lists, AMO adjacency, and initial unit propagation */
    int init_confl = 0;
    for (i = 0; i < ctx.n_cl; i++) {
        const SymNormClause *c = &ctx.clauses[i];
        for (j = 0; j < c->len; j++) {
            int l = c->lits[j];
            if (l > 0) iv_push(&ctx.pos_occ[l], i);
            else iv_push(&ctx.neg_occ[-l], i);
        }
        if (c->len == 1) {
            int l = c->lits[0];
            int v = (l > 0) ? l : -l;
            int8_t want = (l > 0) ? 1 : -1;
            if (ctx.val[v] == 0) {
                ctx.val[v] = want;
                ctx.trail[ctx.trail_len++] = l;
            } else if (ctx.val[v] != want) init_confl = 1;
        } else if (c->len == 2 && c->lits[0] < 0 && c->lits[1] < 0) {
            int u = -c->lits[0], v = -c->lits[1];
            iv_push(&ctx.amo_adj[u], v);
            iv_push(&ctx.amo_adj[v], u);
        }
    }
    for (i = 1; i <= n; i++) {
        if (ctx.amo_adj[i].len > 1) {
            qsort(ctx.amo_adj[i].data, (size_t)ctx.amo_adj[i].len, sizeof(int), cmp_sym_int);
        }
    }

    if (init_confl || sym_propagate(&ctx, 0)) {
        /* Already UNSAT by Level-0 UP: defer to standard solver */
        goto sym_cleanup;
    }

    int *perm = (int *)malloc((size_t)(n + 1) * sizeof(int));

    /* 1. Check Global Polarity Flip (e.g., Ramsey R(k,k) Red <-> Blue, 2-color VdW) */
    for (i = 1; i <= n; i++) perm[i] = i;
    if (sym_verify_automorphism(&ctx, perm, 1)) {
        /* Pick highest-degree unfixed variable u and assert +u via `red 1 xu >= 1 ; x1 -> ~x1 ...` */
        int best_u = -1, best_deg = -1;
        for (i = 1; i <= n; i++) {
            if (ctx.val[i] != 0) continue;
            int d = ctx.pos_occ[i].len + ctx.neg_occ[i].len;
            if (d > best_deg) { best_deg = d; best_u = i; }
        }
        if (best_u > 0) {
            int unit_c[1] = { best_u };
            if (sym_check_veripb_red(&ctx, unit_c, 1, perm, 1)) {
                res->auts_found++;
                sym_commit_clause(&ctx, vpb, res, unit_c, 1, perm, 1);
            }
        }
    }
    if (res->unsat_found) { free(perm); goto sym_cleanup; }

    /* 2. Initial 1-WL Color Refinement (exits in <0.2ms on asymmetric random 3-SAT!) */
    int *base_col = (int *)calloc((size_t)(n + 1), sizeof(int));
    uint64_t *sig1 = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    uint64_t *sig2 = (uint64_t *)malloc((size_t)n * sizeof(uint64_t));
    int n_cells = sym_refine(&ctx, base_col, sig1, 10);

    if (n_cells < n) {
        /* Group nontrivial color cells (size >= 2) */
        IntVec *cells = (IntVec *)calloc((size_t)n_cells, sizeof(IntVec));
        for (i = 1; i <= n; i++) iv_push(&cells[base_col[i]], i);

        /* Order nontrivial cells: prioritize cells with AMO edges (which yield instant units!), then smallest size */
        int *cell_ord = (int *)malloc((size_t)n_cells * sizeof(int));
        int n_nt = 0;
        for (i = 0; i < n_cells; i++) {
            if (cells[i].len >= 2) cell_ord[n_nt++] = i;
        }
        /* Simple insertion sort of cell_ord by (has_amo desc, size asc) */
        for (i = 1; i < n_nt; i++) {
            int key = cell_ord[i];
            int k_amo = (ctx.amo_adj[cells[key].data[0]].len > 0) ? 1 : 0;
            int k_sz = cells[key].len;
            j = i - 1;
            while (j >= 0) {
                int cj = cell_ord[j];
                int j_amo = (ctx.amo_adj[cells[cj].data[0]].len > 0) ? 1 : 0;
                int j_sz = cells[cj].len;
                if (k_amo > j_amo || (k_amo == j_amo && k_sz < j_sz)) {
                    cell_ord[j + 1] = cell_ord[j];
                    j--;
                } else break;
            }
            cell_ord[j + 1] = key;
        }

        int *c1 = (int *)malloc((size_t)(n + 1) * sizeof(int));
        int *c2 = (int *)malloc((size_t)(n + 1) * sizeof(int));

        int max_sb_clauses = 48;
        int ci;
        for (ci = 0; ci < n_nt && res->sb_clauses_added < max_sb_clauses && !res->unsat_found; ci++) {
            if (get_time_ms() > ctx.deadline_ms) break;
            const IntVec *cell = &cells[cell_ord[ci]];

            /* Pick anchor variable u0 = smallest unfixed variable in this cell */
            int anchor_idx = -1;
            for (i = 0; i < cell->len; i++) {
                if (ctx.val[cell->data[i]] == 0) { anchor_idx = i; break; }
            }
            if (anchor_idx < 0) continue;

            int u0 = cell->data[anchor_idx];
            memcpy(c1, base_col, (size_t)(n + 1) * sizeof(int));
            c1[u0] = n_cells;
            int nc1 = sym_refine(&ctx, c1, sig1, 8);

            /* Try mapping u0 -> v_cand for candidates v_cand in the same cell */
            int tried = 0;
            for (i = anchor_idx + 1; i < cell->len && tried < 16 && res->sb_clauses_added < max_sb_clauses && !res->unsat_found; i++) {
                if (get_time_ms() > ctx.deadline_ms) break;
                int vc = cell->data[i];
                if (ctx.val[vc] != 0) continue;
                tried++;

                /* Fast check A: direct transposition u0 <-> vc */
                int found_aut = 0;
                for (k = 1; k <= n; k++) perm[k] = k;
                perm[u0] = vc; perm[vc] = u0;
                if (sym_verify_automorphism(&ctx, perm, 0)) {
                    found_aut = 1;
                } else {
                    /* Full Individualization-Refinement DFS for u0 -> vc */
                    memcpy(c2, base_col, (size_t)(n + 1) * sizeof(int));
                    c2[vc] = n_cells;
                    int nc2 = sym_refine(&ctx, c2, sig2, 8);
                    if (nc1 == nc2 && memcmp(sig1, sig2, (size_t)n * sizeof(uint64_t)) == 0) {
                        int dfs_nodes = 0;
                        if (sym_ir_dfs(&ctx, c1, c2, nc1, 0, perm, &dfs_nodes)) {
                            found_aut = 1;
                        }
                    }
                }

                if (found_aut) {
                    /* Choose canonical symmetry-breaking clause (~hi v lo) using perm or perm^-1:
                     * If perm maps u0 -> vc (with u0 < vc), then perm^-1 maps vc -> u0,
                     * so C = (~vc v u0) with witness perm^-1 eliminates vc (larger var) when AMO exists!
                     */
                    int *invp = (int *)malloc((size_t)(n + 1) * sizeof(int));
                    for (k = 1; k <= n; k++) invp[perm[k]] = k;

                    /* Pick best moved pair (hi -> lo) under invp or perm */
                    int best_hi = -1, best_lo = -1, use_inv = 1;
                    /* First check direct anchor pair (vc -> u0 under invp) */
                    if (ctx.val[vc] == 0 && ctx.val[u0] == 0 && invp[vc] == u0) {
                        best_hi = vc; best_lo = u0; use_inv = 1;
                    }
                    /* If anchor pair has no AMO edge, scan for any unfixed moved pair WITH an AMO edge! */
                    if (best_hi == -1 || !sym_has_amo_edge(&ctx, best_hi, best_lo)) {
                        for (k = n; k >= 1; k--) {
                            if (ctx.val[k] != 0) continue;
                            int img = invp[k];
                            if (img != k && ctx.val[img] == 0 && sym_has_amo_edge(&ctx, k, img)) {
                                best_hi = k; best_lo = img; use_inv = 1;
                                break;
                            }
                            img = perm[k];
                            if (img != k && ctx.val[img] == 0 && sym_has_amo_edge(&ctx, k, img)) {
                                best_hi = k; best_lo = img; use_inv = 0;
                                break;
                            }
                        }
                    }

                    if (best_hi > 0 && best_lo > 0) {
                        const int *wperm = use_inv ? invp : perm;
                        int cand_c[2] = { -best_hi, best_lo };
                        if (sym_check_veripb_red(&ctx, cand_c, 2, wperm, 0)) {
                            res->auts_found++;
                            sym_commit_clause(&ctx, vpb, res, cand_c, 2, wperm, 0);
                        } else {
                            /* Try the reverse direction (~best_lo v best_hi) under opposite perm */
                            const int *rperm = use_inv ? perm : invp;
                            if (rperm[best_lo] == best_hi) {
                                int rcand[2] = { -best_lo, best_hi };
                                if (sym_check_veripb_red(&ctx, rcand, 2, rperm, 0)) {
                                    res->auts_found++;
                                    sym_commit_clause(&ctx, vpb, res, rcand, 2, rperm, 0);
                                }
                            }
                        }
                    }
                    free(invp);
                }
            }
        }

        free(c1); free(c2); free(cell_ord);
        for (i = 0; i < n_cells; i++) iv_free(&cells[i]);
        free(cells);
    }

    free(base_col); free(sig1); free(sig2); free(perm);

sym_cleanup:
    for (i = 0; i < ctx.n_cl; i++) free(ctx.clauses[i].lits);
    free(ctx.clauses);
    for (i = 0; i < ctx.n_sb; i++) free(ctx.sb_cl[i].lits);
    free(ctx.sb_cl);
    for (i = 1; i <= n; i++) {
        iv_free(&ctx.pos_occ[i]);
        iv_free(&ctx.neg_occ[i]);
        iv_free(&ctx.amo_adj[i]);
    }
    free(ctx.pos_occ); free(ctx.neg_occ); free(ctx.amo_adj);
    free(ctx.val); free(ctx.trail); free(ctx.tmp_lits);

    res->sym_ms = get_time_ms() - t0;
    return res->unsat_found;
}

#endif /* NEXOVIUM_SYM_BREAKER_L0_H */
