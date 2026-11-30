TEX = layer_induced_collatz

all: $(TEX).pdf

$(TEX).pdf: $(TEX).tex references.bib
	pdflatex -interaction=nonstopmode $(TEX).tex
	bibtex $(TEX)
	pdflatex -interaction=nonstopmode $(TEX).tex
	pdflatex -interaction=nonstopmode $(TEX).tex

clean:
	rm -f $(TEX).aux $(TEX).bbl $(TEX).blg $(TEX).log $(TEX).out $(TEX).toc

distclean: clean
	rm -f $(TEX).pdf

.PHONY: all clean distclean
