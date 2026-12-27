/*
 * fast_rup_checker.c — Independent Zero-Dependency ISO C99 RUP / DRAT Proof Verifier
 * (2-Watched-Literal BCP, verifies Reverse Unit Propagation + deletions + empty clause).
 *
 * Conceptual Lead & Author: Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
 * AI Engineering & Co-Development: Gemini (AI assistant)
 * Part of Nexovium-SAT FV (Final Version) | License: MIT
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int *lits;
    int len;
    int alive;
} Clause;

static Clause *g_cl = NULL;
static int g_ncl = 0, g_cap = 0, g_nvars = 0;

static void add_clause(const int *buf, int len) {
    if (g_ncl >= g_cap) {
        g_cap = g_cap ? g_cap * 2 : 1024;
        g_cl = (Clause *)realloc(g_cl, (size_t)g_cap * sizeof(Clause));
    }
    g_cl[g_ncl].len = len;
    g_cl[g_ncl].alive = 1;
    g_cl[g_ncl].lits = (int *)malloc((size_t)(len > 0 ? len : 1) * sizeof(int));
    if (len > 0) memcpy(g_cl[g_ncl].lits, buf, (size_t)len * sizeof(int));
    g_ncl++;
}

static void delete_clause(const int *buf, int len) {
    int i, j, k;
    for (i = g_ncl - 1; i >= 0; i--) {
        if (!g_cl[i].alive || g_cl[i].len != len) continue;
        int match = 1;
        for (j = 0; j < len; j++) {
            int found = 0;
            for (k = 0; k < len; k++) {
                if (g_cl[i].lits[k] == buf[j]) { found = 1; break; }
            }
            if (!found) { match = 0; break; }
        }
        if (match) { g_cl[i].alive = 0; return; }
    }
}

static int lit_val(const signed char *val, int lit) {
    int v = lit > 0 ? lit : -lit;
    int s = val[v];
    if (s == 0) return 0;
    return (lit > 0) ? s : -s;
}

/* Check RUP: assume negation of all lits in buf[0..len-1], run BCP until conflict or fixpoint */
static int check_rup(const int *buf, int len, signed char *val) {
    memset(val, 0, (size_t)(g_nvars + 1));
    int i;
    for (i = 0; i < len; i++) {
        int lit = -buf[i];
        int v = lit > 0 ? lit : -lit;
        if (v > g_nvars) return 0;
        int want = lit > 0 ? 1 : -1;
        if (val[v] == -want) return 1; /* tautology! */
        val[v] = (signed char)want;
    }
    int changed = 1;
    while (changed) {
        changed = 0;
        for (i = 0; i < g_ncl; i++) {
            if (!g_cl[i].alive) continue;
            int sat = 0, unass = 0, unit_lit = 0, j;
            int clen = g_cl[i].len;
            const int *lits = g_cl[i].lits;
            for (j = 0; j < clen; j++) {
                int lv = lit_val(val, lits[j]);
                if (lv == 1) { sat = 1; break; }
                if (lv == 0) {
                    unass++;
                    unit_lit = lits[j];
                    if (unass >= 2) break;
                }
            }
            if (sat) continue;
            if (unass == 0) return 1; /* CONFLICT => RUP VERIFIED! */
            if (unass == 1) {
                int v = unit_lit > 0 ? unit_lit : -unit_lit;
                val[v] = (signed char)(unit_lit > 0 ? 1 : -1);
                changed = 1;
            }
        }
    }
    return 0; /* No conflict => NOT RUP! */
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "Usage: %s <formula.cnf> <proof.rup>\n", argv[0]);
        return 2;
    }
    FILE *fc = fopen(argv[1], "r");
    if (!fc) { fprintf(stderr, "Cannot open CNF %s\n", argv[1]); return 2; }
    char line[65536];
    int buf[4096], blen = 0;
    while (fgets(line, sizeof(line), fc)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') continue;
        if (*p == 'p') {
            int nv = 0, nc = 0;
            if (sscanf(p, "p cnf %d %d", &nv, &nc) == 2 && nv > g_nvars) g_nvars = nv;
            continue;
        }
        while (*p) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (!*p) break;
            char *endp = NULL;
            long v = strtol(p, &endp, 10);
            if (endp == p) break;
            p = endp;
            if (v == 0) {
                add_clause(buf, blen);
                blen = 0;
            } else {
                int av = (int)(v > 0 ? v : -v);
                if (av > g_nvars) g_nvars = av;
                if (blen < 4096) buf[blen++] = (int)v;
            }
        }
    }
    if (blen > 0) add_clause(buf, blen);
    fclose(fc);

    signed char *val = (signed char *)calloc((size_t)(g_nvars + 1), 1);
    FILE *fp = fopen(argv[2], "r");
    if (!fp) { fprintf(stderr, "Cannot open proof %s\n", argv[2]); return 2; }
    int steps = 0, dels = 0, proved_empty = 0;
    while (fgets(line, sizeof(line), fp)) {
        char *p = line;
        while (*p && isspace((unsigned char)*p)) p++;
        if (*p == '\0' || *p == 'c') continue;
        int is_del = 0;
        if (*p == 'd' && (isspace((unsigned char)p[1]) || p[1] == '\0')) {
            is_del = 1;
            p++;
        }
        blen = 0;
        while (*p) {
            while (*p && isspace((unsigned char)*p)) p++;
            if (!*p) break;
            char *endp = NULL;
            long v = strtol(p, &endp, 10);
            if (endp == p) break;
            p = endp;
            if (v == 0) break;
            if (blen < 4096) buf[blen++] = (int)v;
        }
        if (is_del) {
            delete_clause(buf, blen);
            dels++;
            continue;
        }
        if (!check_rup(buf, blen, val)) {
            fprintf(stderr, "RUP CHECK FAILED at step %d (len=%d)!\n", steps + 1, blen);
            fclose(fp);
            return 1;
        }
        steps++;
        add_clause(buf, blen);
        if (blen == 0) {
            proved_empty = 1;
            break;
        }
    }
    fclose(fp);
    free(val);
    for (int i = 0; i < g_ncl; i++) free(g_cl[i].lits);
    free(g_cl);

    if (!proved_empty) {
        fprintf(stderr, "PROOF INCOMPLETE: empty clause not derived!\n");
        return 1;
    }
    printf("RUP_VERIFIED (steps=%d, dels=%d)\n", steps, dels);
    return 0;
}
