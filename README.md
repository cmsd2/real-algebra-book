# Real Algebra for Computer Simplification

[![Read the book](https://img.shields.io/badge/read-the_book-7a1f1f)](https://cmsd2.github.io/real-algebra-book/)

A proof-based book on the real algebra behind computer simplification,
for readers with two first-year university courses in mathematics: signs
and roots of polynomials, resultants, cylindrical algebraic decomposition,
and where rewrite rules for logarithms, powers and roots hold.

## Layout

- `_quarto.yml`, `index.qmd`, `chapters/*.qmd`: the book, as a Quarto
  book that renders to HTML and PDF.
- `chapters/solutions/_NN-name.qmd`: worked solutions, included by the
  solutions appendix.
- `bib/`: the bibliography, one file per chapter plus `main.bib` for
  shared entries. Entries carry DOIs checked against Crossref.
- `checks/`: helpers for the hidden checks. Chapters call them from
  cells marked `include: false`.
- `lean/`: Lean 4 proofs of selected theorems against Mathlib. Each
  theorem's doc comment names the label of the result it checks.
- `assets/`: the HTML styles, and Latin Modern fonts so the web edition
  matches the PDF.
- `.github/workflows/publish.yml`: renders both editions and publishes
  them to GitHub Pages on every push to `master`.
- `CONTRIBUTING.md`: the writing guide.

## Building

```bash
make html   # renders to _book/, running every hidden check
make pdf    # the same, through LuaLaTeX
make lean   # builds the Lean proofs
```

Rendering stops with an error if any check fails.

Requirements: Quarto, a TeX distribution with LuaLaTeX, uv (for the
Python environment in `.venv`), elan (for Lean) and, if the checks use
it, Maxima. The first `make lean` needs Mathlib's prebuilt cache:
`cd lean && lake exe cache get`.

## Licence

The text is released under the Creative Commons Attribution 4.0
International licence (CC BY 4.0). See `LICENSE`.
