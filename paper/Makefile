TEX = layer_induced_collatz
JIS_TEX = robinson_nonexistence_of_collatz_cycles

all: $(TEX).pdf $(JIS_TEX).pdf

jis: $(JIS_TEX).pdf

check-ascii:
	@if grep -Pn '[^\x00-\x7F]' $(JIS_TEX).tex references.bib; then \
		echo "ERROR: non-ASCII characters found above"; exit 1; \
	else \
		echo "ASCII check passed: $(JIS_TEX).tex references.bib"; \
	fi

$(TEX).pdf: $(TEX).tex references.bib
	pdflatex -interaction=nonstopmode $(TEX).tex
	bibtex $(TEX)
	pdflatex -interaction=nonstopmode $(TEX).tex
	pdflatex -interaction=nonstopmode $(TEX).tex

$(JIS_TEX).pdf: check-ascii $(JIS_TEX).tex
	pdflatex -interaction=nonstopmode $(JIS_TEX).tex
	pdflatex -interaction=nonstopmode $(JIS_TEX).tex

clean:
	rm -f $(TEX).aux $(TEX).bbl $(TEX).blg $(TEX).log $(TEX).out $(TEX).toc \
	      $(JIS_TEX).aux $(JIS_TEX).bbl $(JIS_TEX).blg $(JIS_TEX).log $(JIS_TEX).out $(JIS_TEX).toc

distclean: clean
	rm -f $(TEX).pdf $(JIS_TEX).pdf

.PHONY: all jis check-ascii clean distclean
