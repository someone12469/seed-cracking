# Lean build/audit helpers for proofs/xsinv-optimization.
LAKE ?= lake

.PHONY: all build audit verify clean help

all: audit

build:
	$(LAKE) build

audit: build
	$(LAKE) env lean XSinV/Opt/FinalAxiomAudit.lean

verify: audit

clean:
	$(LAKE) clean

help:
	@printf '%s\n' \
	  'Targets:' \
	  '  make          build the proof and run the axiom audit (same as verify)' \
	  '  make build    lake build' \
	  '  make audit    lake build, then run XSinV/Opt/FinalAxiomAudit.lean' \
	  '  make verify   alias for audit' \
	  '  make clean    lake clean'
