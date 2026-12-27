CC ?= gcc
CFLAGS ?= -O3 -march=native -flto=auto -std=c99 -Wall -Wextra -Wpedantic -Isrc
LDFLAGS ?= -lm

SOLVER := bin/nexovium_sat_fv
SIEVE  := bin/nexovium_sieve_128
RUPCHK := bin/fast_rup_checker
HEADERS := src/flat_cnf.h src/veripb_logger.h src/layer0_engine.h src/scale_quad_l0.h src/sym_breaker_l0.h src/turbo_cdcl.h

.PHONY: all clean test discoveries

all: $(SOLVER) $(SIEVE) $(RUPCHK)

$(SOLVER): src/nexovium_sat_fv.c $(HEADERS)
	mkdir -p bin
	$(CC) $(CFLAGS) src/nexovium_sat_fv.c -o $(SOLVER) $(LDFLAGS)

$(SIEVE): src/nexovium_sieve_128.c
	mkdir -p bin
	$(CC) $(CFLAGS) src/nexovium_sieve_128.c -o $(SIEVE)

$(RUPCHK): src/fast_rup_checker.c
	mkdir -p bin
	$(CC) $(CFLAGS) src/fast_rup_checker.c -o $(RUPCHK)

test: all
	python3 scripts/test_suite_fv.py

discoveries: all
	python3 discoveries/binary_22_subset_sum_proof.py
	python3 discoveries/exact_dichotomy_verifier.py
	python3 discoveries/certify_quadratic_ramsey.py

clean:
	rm -f $(SOLVER) $(SOLVER).exe $(SIEVE) $(SIEVE).exe $(RUPCHK) $(RUPCHK).exe
