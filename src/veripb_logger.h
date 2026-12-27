/*
 * veripb_logger.h - High-Throughput Buffered ISO C99 VeriPB 2.0 Proof Logger
 *
 * Uses a 64 KB output buffer via setvbuf() for fast million-clause proof logging.
 * Emits official VeriPB 2.0 (.pbp) files covering all Nexovium-SAT FV layers
 * (Super-Layer-0, Layer A, Layer A+B, Layer B, Layer S, Layer C, and Turbo-CDCL).
 *
 * Conceptual Lead & Author: Abdessamad Silmi (Student at École Normale Supérieure de Kouba - ENSK, ORCID: 0009-0006-1208-9809)
 * AI Engineering & Co-Development: Gemini (AI assistant) | License: MIT.
 */

#ifndef NEXOVIUM_VERIPB_LOGGER_H
#define NEXOVIUM_VERIPB_LOGGER_H

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    FILE *fp;
    char *io_buf;
    char path[1024];
    int active;
    int finished;
    int orig_vars;
    int orig_clauses;
    int next_id;
    int next_aux_var;
    long long pol_steps;
    long long rup_steps;
    long long red_steps;
} VeriPbLog;

static void vpb_init(VeriPbLog *v, const char *path, int orig_vars, int orig_clauses) {
    memset(v, 0, sizeof(*v));
    v->orig_vars = orig_vars;
    v->orig_clauses = orig_clauses;
    v->next_id = orig_clauses + 1;
    v->next_aux_var = orig_vars + 1;
    if (!path || !path[0]) return;
    strncpy(v->path, path, sizeof(v->path) - 1);
    v->path[sizeof(v->path) - 1] = '\0';
    v->fp = fopen(path, "w");
    if (!v->fp) {
        fprintf(stderr, "Error: cannot open VeriPB proof file for writing: %s\n", path);
        return;
    }
    v->io_buf = (char *)malloc(65536);
    if (v->io_buf) setvbuf(v->fp, v->io_buf, _IOFBF, 65536);
    v->active = 1;
    fprintf(v->fp, "pseudo-Boolean proof version 2.0\n");
    fprintf(v->fp, "f %d\n", orig_clauses);
}

static int vpb_alloc_aux(VeriPbLog *v) {
    return v->next_aux_var++;
}

static int vpb_emit_rup_clause(VeriPbLog *v, const int *lits, int len) {
    if (!v || !v->active || !v->fp || v->finished) return 0;
    int i;
    fputs("rup", v->fp);
    for (i = 0; i < len; i++) {
        int l = lits[i];
        if (l > 0) fprintf(v->fp, " 1 x%d", l);
        else       fprintf(v->fp, " 1 ~x%d", -l);
    }
    fputs(" >= 1 ;\n", v->fp);
    v->rup_steps++;
    return v->next_id++;
}

static int vpb_emit_red_clause(VeriPbLog *v, const int *lits, int len, const char *witness) {
    if (!v || !v->active || !v->fp || v->finished) return 0;
    int i;
    fputs("red", v->fp);
    for (i = 0; i < len; i++) {
        int l = lits[i];
        if (l > 0) fprintf(v->fp, " 1 x%d", l);
        else       fprintf(v->fp, " 1 ~x%d", -l);
    }
    if (witness && witness[0]) {
        fprintf(v->fp, " >= 1 ; %s\n", witness);
    } else {
        fputs(" >= 1 ;\n", v->fp);
    }
    v->red_steps++;
    return v->next_id++;
}

static int vpb_emit_pol(VeriPbLog *v, const char *rpn) {
    if (!v || !v->active || !v->fp || v->finished) return 0;
    fprintf(v->fp, "pol %s\n", rpn);
    v->pol_steps++;
    return v->next_id++;
}

static void vpb_finish_unsat(VeriPbLog *v, int contra_id) {
    if (!v || !v->active || !v->fp || v->finished) return;
    if (contra_id <= 0) {
        contra_id = vpb_emit_rup_clause(v, NULL, 0);
    }
    fprintf(v->fp, "output NONE\n");
    fprintf(v->fp, "conclusion UNSAT : %d\n", contra_id);
    fprintf(v->fp, "end pseudo-Boolean proof\n");
    fflush(v->fp);
    fclose(v->fp);
    v->fp = NULL;
    free(v->io_buf);
    v->io_buf = NULL;
    v->finished = 1;
}

static void vpb_abort(VeriPbLog *v) {
    if (!v) return;
    if (v->fp) {
        fclose(v->fp);
        v->fp = NULL;
    }
    free(v->io_buf);
    v->io_buf = NULL;
    if (v->active && !v->finished && v->path[0]) {
        remove(v->path);
    }
    v->active = 0;
}

#endif /* NEXOVIUM_VERIPB_LOGGER_H */
