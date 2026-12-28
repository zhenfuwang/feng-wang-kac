# The TeX file also builds on its own with three pdfLaTeX runs.
PDFLATEX ?= pdflatex
export SOURCE_DATE_EPOCH ?= 1798416000
export TZ = UTC
FLAGS = -no-shell-escape -halt-on-error -file-line-error -interaction=nonstopmode -output-directory=.build

.PHONY: pdf check
pdf:
	@mkdir -p .build
	@for pass in 1 2 3; do \
		$(PDFLATEX) $(FLAGS) Kac-Landau.tex > .build/run-$$pass.log || \
		{ tail -45 .build/run-$$pass.log; exit 1; }; \
	done
	@if grep -E 'Warning:|Overfull|Undefined control sequence|Missing character:' .build/Kac-Landau.log; then exit 1; fi
	@cp .build/Kac-Landau.pdf Kac-Landau.pdf
	@grep 'Output written on' .build/run-3.log

check:
	cd .. && lake build && lake test && lake env lean paper/CheckPaper.lean && lake env lean paper/ReviewChecks.lean
