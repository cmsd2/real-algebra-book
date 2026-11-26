# Writing guide

How the book is written, so that chapters by different hands read as
one book. Chapter 1 (`chapters/01-signs-on-the-line.qmd`) is the model for
everything here; read it before writing.

## Readers

The reader has finished two first-year university courses in
mathematics. Do not name any particular course, module or institution
in the book. They know:

- algebra, functions and graphs, inequalities, trigonometry, sequences
  and series, Taylor polynomials, differentiation and integration, all
  at a computational level (limits and continuity informally);
- vectors, matrices, 2 × 2 and 3 × 3 determinants, eigenvalues of
  2 × 2 matrices, linear transformations of the plane;
- complex numbers in Cartesian, polar and exponential form, the
  principal argument in $(-\pi, \pi]$, $n$th roots of complex numbers;
- the division theorem for integers, Euclid's algorithm, Bézout's
  identity, congruences;
- polynomial long division and partial fractions; conics;
  first-order differential equations; counting;
- proof: direct, by contradiction, by contrapositive, by induction,
  counterexamples, implications and equivalences.

They have not met: a precise definition of continuity, the
intermediate value theorem as a theorem, the fundamental theorem of
algebra, fields and rings beyond the familiar number systems,
determinants of $n \times n$ matrices, connectedness. Anything beyond
the list must be developed in the text or quoted with a precise
reference. Where the book quotes a theorem it does not prove (the
intermediate value theorem, the fundamental theorem of algebra), say
so and cite a proof.

## Shape of a chapter

- An opening of one to three paragraphs saying what the chapter does
  and why the book needs it. No signposting ("In this chapter we
  will...").
- Numbered sections (`## Title {#sec-...}`), each mixing narrative,
  definitions, theorems with proofs, and worked examples.
- A "Notes and further reading" section citing the bibliography.
- An "Exercises" section of 6 to 10 exercises, ranging from routine
  computation to short proofs. Every exercise has a worked solution in
  `chapters/solutions/_<chapter file stem>.qmd`.

Use Quarto's cross-referenceable blocks: `::: {#def-...}`,
`::: {#thm-...}`, `::: {#lem-...}`, `::: {#cor-...}`, `::: {#exm-...}`,
`::: {#exr-...}`, with a `## Name` line inside when the result has a
name, and `::: {.proof}` for proofs. Number displayed equations that
are referred to: `$$ ... $$ {#eq-...}`.

Never start a line with a cross-reference (`@label` or `(@label)`).
Pandoc can read it as an example-list marker, and every later reference
to that label then prints as a bare number. Put the reference later in
the sentence.

## Introducing new material

Every new idea is led into before it is formalised. Section 1.1 of
chapter 1 ("When does a logarithm rule hold?") is the model.

- Order: motivation (what question the idea answers), then a small
  concrete example with numbers that shows the idea at work, then the
  definition, then theorems and proofs, then further examples.
- Define every term before using it: in a `def-` block when the book
  uses the object or property again, otherwise in italics where it
  first appears. Introduce each symbol where it is defined, and never
  use one before that.
- Use standard mathematical terminology. Avoid informal coinages; if an
  everyday word helps the intuition, pair it with the standard term the
  first time.
- When a definition is subtle, say why it is the right one by showing
  what goes wrong with the obvious alternative.
- After displaying a formula, say in words what it means. For a matrix,
  say what its rows, columns and entries represent.
- Theorem statements stand on their own: restate the hypotheses rather
  than writing "under the assumptions above".
- When a chapter uses a result from another chapter, recall it in a
  sentence and cite its label before using it.

## Mathematics

- Prove what can be proved at this level, in full. When a proof is out
  of reach, state the result precisely, say that the book does not
  prove it, and cite where a proof can be found (book, chapter or
  theorem number).
- Theorem statements must be exactly true as stated: include every
  hypothesis.
- Prefer a worked example right after each definition or theorem.
- Connect to the reader's background where it is natural.
- A concept is defined once, in the earliest chapter that needs it.
  Later chapters recall it and cite the label.

## Notation

| Object | Notation |
|---|---|
| number systems | $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$; a general field $K$ (`def-field`), of characteristic zero where derivatives matter (`def-characteristic`); $\mathbb{F}_p$ the integers modulo a prime $p$; a commutative ring $R$ (`def-commutative-ring`) |
| polynomials in one variable | $f, g, p, q \in K[x]$; $\deg f$, leading coefficient $\operatorname{lc}(f)$, $f'$ for the formal derivative (`def-poly-derivative`), $f^{(i)}$ for the $i$th derivative |
| degrees of a pair $f, g$ | $m$ and $n$ in chapters 5 to 7; $p$ and $q$ in chapters 8 and 9, where $n$ counts the variables (so $p$ and $q$ never name polynomials there) |
| polynomials in several variables | $K[x_1, \dots, x_n]$, and $K[x_1,\dots,x_{n-1}][x_n]$ when $x_n$ is the main variable; chapters 5 and 7 write $K[x_1, \dots, x_k][y]$, with parameters $x_1, \dots, x_k$ and main variable $y$; in two variables $x$ and $y$, with $y$ the main variable; $\operatorname{lc}_y(f)$, $\deg_y f$, $\partial f/\partial x_n$ |
| specialisation | $f_{\mathbf a} = f(\mathbf a, y)$ (chapters 5 and 7), $f(\mathbf{a}, x_n)$ (chapters 8 to 11) |
| greatest common divisor | $\gcd(f, g)$, monic; remainder $\operatorname{rem}(f, g)$, quotient $\operatorname{quo}(f, g)$, pseudo-remainder $\operatorname{prem}(A, B)$ |
| sign | $\operatorname{sgn} a \in \{-1, 0, 1\}$ |
| sign variations | $\operatorname{Var}(a_0, \dots, a_k)$; $V(a)$ for the variations of a Sturm sequence at $a$; $\operatorname{pos}(f)$ for the number of positive roots |
| Sturm sequence of $f$ and $g$ | $\operatorname{Sturm}(f, g) = (h_0, h_1, \dots, h_k)$ with $h_0 = f$, $h_1 = g$ |
| Tarski query | $\operatorname{TaQ}(g, f; a, b)$ |
| resultant, discriminant | $\operatorname{Syl}(f, g)$, $\operatorname{Res}_y(f, g)$, $\operatorname{disc}_y(f)$; drop the subscript in one variable |
| Bézout matrix | upper part $f_{>p}$, rows $\beta_p = f_{>p} g - g_{>p} f$, Bézoutian $B_{f,g}(s, t)$, $\operatorname{Bez}(f, g)$, hybrid matrix $H(f, g)$; quadratic forms $q(\mathbf z)$ with linear forms $L$ |
| subresultants | $M_j(f, g)$, $S_j(f, g)$, principal subresultant coefficients $\operatorname{psc}_j(f, g)$; chain $S_m, \dots, S_0$ with principal coefficients $R_j$ |
| sets of polynomials | calligraphic: $\mathcal{F}$, basis $\mathcal{B}$; plane projection $\operatorname{Proj}(\mathcal{F})$ (`def-projection-plane`), Collins's projection $\operatorname{PROJ}(\mathcal{F})$ (`def-collins-projection`), McCallum's improved projection $P(\mathcal{A})$ of a squarefree basis $\mathcal{A}$; reductum $\operatorname{red}(f)$ |
| cells, sample points | $C$, $C_1, \dots$; sample point $\mathbf{s}_C$ ($s_C$ on the line); points of $\mathbb{R}^n$ bold, $\mathbf{a} = (a_1, \dots, a_n)$; a cylindrical decomposition $\mathcal{D}$ inducing $\mathcal{D}'$; projection map $\pi$ |
| sections and sectors | graphs of $\xi_1 < \dots < \xi_k$ over a cell $C$; sectors $(\xi_i, \xi_{i+1})$ with $\xi_0 = -\infty$, $\xi_{k+1} = +\infty$ |
| real logarithm | $\ln$ |
| complex functions | principal argument $\operatorname{Arg} z \in (-\pi, \pi]$, principal logarithm $\operatorname{Log} z$, principal power $z^w = \exp(w \operatorname{Log} z)$, principal square root $\sqrt{z}$, unwinding number $\mathcal{K}(z)$, branch cut of an occurrence $B(w)$ |
| formulas | $\Phi$, $\Psi$; quantifiers $\exists$, $\forall$, $Q_i$ in prenex form |

Maxima writes the principal logarithm as `log` and the principal
argument as `carg`. Say so where a chapter first shows Maxima code
that uses them.

Use British spelling.

## Prose style

- Active voice and direct verbs.
- No generic transitions ("Furthermore", "Moreover", "In conclusion").
- No signposting, no hedging, no filler ("in order to", "due to the
  fact that").
- No buzzwords, no flowery adjectives, no inflated significance.
- Avoid lists of exactly three adjectives, verbs or nouns in a row.
- Avoid em dashes; use commas, colons, parentheses or full stops. En
  dashes in names (Cauchy–Schwarz) and ranges are fine.
- Avoid the words "sharp", "grounded" and "load-bearing", and the
  pattern "not just X, it's Y".
- Show how parts fit together instead of calling them complex.
- The book uses "we" in proofs and explanations.

## Checks

Every computed example and every exercise solution gets a hidden check
immediately after it:

````markdown
```{python}
#| include: false
check(...)
```
````

The helpers in `checks/__init__.py` are `check`, `sym_equal`, `close`,
`maxima`, `maxima_zero`, `known_wrong_value` and `num_grad`;
`checks/show.py` has `maxima_show` and `maxima_show_after` (a listing
that builds on definitions shown earlier). Each chapter starts with one
hidden cell importing what it needs; chapter-specific helpers go in
a new module such as `checks/ch03.py`. Maxima code that a chapter shows
and another chapter or the solutions reuse lives in these modules
(`CH1_CODE`, `STURM_CODE`, `CH5_CODE`, `CH7_CODE`) or in the `.mac`
files, never as a second copy; where two chapters show their own
versions of one function, a hidden check compares them. Check the
specific numbers and formulas the text states, not just related facts. Use a second system (Maxima, or an
independent library) for identities the text relies on. A failing check
must stop the render: never wrap checks in `try`. All solutions share
one Python session, so prefix their variable names by chapter.

Visible code (`#| echo: true`) is welcome where it teaches. It must run
at render time and be checked by hidden cells, and the prose around it
must explain it so that a reader who skips the code loses nothing.
Write it from scratch: do not copy code, or a code design, from other
projects.

## Lean

Put machine-checked versions of a chapter's key results in
`lean/RealAlgebraBook/ChNN.lean` (namespace `RealAlgebraBook.ChNN`), with a
doc comment on each theorem naming the label it checks, for example
``/-- `thm-...`: ... -/``. Only include proofs that build; never commit
`sorry`. Prefer statements that match the book's theorem closely, using
Mathlib where it already has the result.

## References

Cite with `[@key]` or `@key [ch. 5]`. Each chapter adds its entries to
its own file, `bib/<chapter file stem>.bib`. Every entry needs a DOI or a stable URL,
checked against the publisher or Crossref
(`https://api.crossref.org/works/<doi>`); papers from arXiv cite their
arXiv identifier. Do not cite sources you have not seen. Entries cited
by more than one chapter belong in `bib/main.bib`.

## Labels other chapters may cite

Labels are global across the book. Give section and equation labels a
prefix naming the chapter's topic (`sec-chain-...`, `eq-gd-...`), and
before adding a generic label check that no other chapter defines it.

The table lists the labels that other chapters cite, and
`def-subres-chain`. Keep each of them, or update every reference.
Section labels are not listed; cite the section that holds a result
when no label fits.

| Chapter | Labels |
|---|---|
| 1 | `def-polynomial-function`, `lem-signs-root-count`, `thm-ivt` (quoted), `thm-sign-between-roots`, `lem-sign-at-infinity`, `cor-signs-root-bound`, `def-cell-line` (cells of a decomposition of the line), `def-sign-invariant`, `thm-cells-sign-invariant`, `thm-signs-sets-cells`, `thm-decide-one-variable`, `exm-signs-cubic`, `exm-signs-log-proviso` (the opening example) |
| 2 | `def-field`, `def-characteristic`, `thm-division`, `cor-poly-factor`, `lem-poly-degree-product`, `def-gcd-poly`, `thm-euclid-poly`, `thm-bezout-poly`, `lem-poly-coprime-divides`, `lem-poly-common-roots`, `def-multiplicity`, `def-poly-derivative`, `thm-repeated-root-derivative`, `lem-poly-multiplicity-derivative`, `thm-unique-factorisation`, `thm-squarefree-part`, `thm-fta` (quoted), `cor-fta-linear`, `lem-poly-conjugate-roots`, `thm-cauchy-bound` |
| 3 | `thm-count-rolle` and `thm-count-mvt` (quoted), `lem-count-increasing`, `def-sturm-sequence` (of a pair $f, g$), `thm-sturm`, `lem-sign-at-root`, `thm-root-isolation`, `lem-count-simple-sign-change` |
| 4 | `def-minimal-polynomial`, `lem-alg-gauss`, `def-isolating-interval`, `thm-thom-lemma`, `thm-root-separation` (quoted) |
| 5 | `def-sylvester`, `def-resultant`, `lem-res-swap`, `lem-res-linear`, `thm-common-factor`, `thm-resultant-combination` ($\operatorname{Res}(f, g) = uf + vg$), `lem-res-scalar`, `lem-res-product`, `cor-res-monomial`, `thm-resultant-specialisation` (four parts; part 4 is the case where the resultant vanishes), `def-discriminant`, `thm-discriminant-repeated`, `def-integral-domain`, `def-bezout-matrix`, `thm-bezout-det`, `def-signature`, `thm-sylvester-inertia` (quoted), `thm-hermite`, `cor-hermite-count` |
| 6 | `sec-res-algebraic` (the chapter), `thm-res-composed` (polynomials for $\alpha + \beta$ and $\alpha\beta$), `thm-res-locate` (isolating intervals for sums and products), `def-simple-extension` ($\mathbb{Q}(\alpha)$), `lem-simple-extension` (arithmetic, inverses and signs in $\mathbb{Q}(\alpha)$), `thm-res-norm` ($\operatorname{Res}_y(m(y), g(x, y))$) |
| 7 | `def-psc`, `lem-psc-swap`, `thm-gcd-degree-psc`, `def-subres-chain`, `thm-psc-specialisation` |
| 8 | `thm-projection-complex`, `def-semialgebraic`, `thm-proj-semialgebraic-line`, `def-formula`, `thm-tarski-seidenberg` (stated; proved as `cor-qe-tarski-seidenberg`), `def-connected`, `lem-proj-ivt-connected`, `cor-proj-sign-connected`, `thm-proj-intervals-connected`, `lem-proj-locally-constant` |
| 9 | `thm-continuity-roots` (quoted), `def-section-sector`, `def-stack`, `lem-del-stack-connected`, `def-delineable`, `thm-delineable-root-count`, `cor-del-sign-invariant`, `thm-degree-gcd-invariant`, `cor-del-psc-delineable` |
| 10 | `def-projection-plane`, `lem-cad-plane-no-vanishing`, `thm-projection-plane`, `def-cad`, `thm-cad-plane`, `exm-circle-line`, `exm-cusp-circle` |
| 11 | `def-cylindrical-decomposition`, `thm-collins-projection`, `thm-cad-exists`, `thm-cad-cost` (quoted) |
| 12 | `lem-qe-truth-invariant`, `thm-decide-sentence`, `thm-qe-cad`, `cor-qe-tarski-seidenberg` |
| 13 | `lem-cuts-exp-one`, `thm-cuts-continuous`, `thm-cuts-composite`, `exm-cuts-square`, `thm-log-product-unwinding`, `cor-cuts-log-combination`, `exm-cuts-chapter-one`, `thm-power-unwinding` |
| 14 | none |
| A | `def-commutative-ring`, `lem-det-transpose`, `lem-det-rows`, `thm-laplace`, `def-adjugate`, `thm-adjugate`, `thm-det-zero-dependent` |
| B | none |

## Conventions settled while writing

- Principal subresultant coefficients: $\operatorname{psc}_j(f, g)$ is
  defined for $0 \le j < \min(\deg f, \deg g)$, in either order of
  degrees; $\operatorname{psc}_0(f, g) = \operatorname{Res}(f, g)$
  exactly; swapping $f$ and $g$ changes $\operatorname{psc}_j$ at most
  in sign. `thm-gcd-degree-psc` reads: for $0 \le e < \min(\deg f, \deg g)$,
  $\deg \gcd(f, g) = e$ if and only if $\operatorname{psc}_j = 0$ for
  all $j < e$ and $\operatorname{psc}_e \ne 0$.
- `def-delineable` requires $f(\mathbf{a}, x_n)$ never to be the zero
  polynomial on the set; `cor-del-psc-delineable` needs leading
  coefficients that vanish nowhere on the set, not merely
  sign-invariant ones.
- Bibliography entries cited by several chapters live in
  `bib/main.bib`: `abbott2015understanding`, `abramowitz1972handbook`,
  `basu2006algorithms`, `beaumont2007testing`, `caviness1998quantifier`,
  `collins1975quantifier` (the original), `collins1998quantifier` (its
  reprint in Caviness and Johnson), `dlmf`, `england2024recent`,
  `harris1992algebraic`, `jirstrand1995cylindrical`, `maxima2026`,
  `mccallum1998improved`, `mishra1993algorithmic`, `tao2016analysis2`.
  Cite these keys rather than adding new entries for the same sources.
- Lines that start with a cross-reference are not caught by
  `scan.py`; check with `grep -n '^ *@' chapters/*.qmd chapters/solutions/*.qmd`
  and fix with the skill's `join_refs.py`. A list item must not start
  with one either.
- Resultants: Maxima 5.50's `resultant` and SymPy 1.14's `resultant`
  return the wrong sign for some inputs, and Maxima's also drops the
  denominators of rational coefficients (`sec-res-notes`). Wherever a
  resultant's value appears, compute it with the book's Sylvester
  determinant: `res` in `checks/ch05.py` in Python, and the Maxima
  function `res` of `CH5_CODE` (shown in chapter 5) in Maxima. The
  built-ins appear only in chapter 5, where the text discusses them, and
  in the `projection` of `checks/cad_plane.mac`, which keeps irreducible
  factors up to sign; a hidden check in chapter 10 compares those
  factors with the ones from `res`.
- A hidden check that records a wrong value of a pinned version of
  Maxima or SymPy, because the text describes it, uses
  `known_wrong_value`, so that an upgrade that fixes the bug fails with
  a message saying so.
- The Tarski–Seidenberg theorem is proved in four steps, set out in
  `sec-cad-plane-cad` and repeated in chapters 11 and 12:
  sign-invariant cylindrical decompositions (chapter 9 and the first
  part of the proof of `thm-cad-exists`), then `thm-qe-cad` through
  Thom's lemma, then `cor-qe-tarski-seidenberg`, and only then the
  semi-algebraic cells of `thm-cad-plane` and `thm-cad-exists`.
- The cells of a cylindrical decomposition are connected by induction
  on the dimension with `lem-del-stack-connected`; chapter 11 says so in
  `sec-cad-n-decompositions` rather than in a lemma of its own.
  `thm-collins-projection` does not ask for a connected set.
- Analytic functions, submanifolds and analytic delineability are
  defined in `sec-del-delineable`; chapter 11 recalls them. Integral
  domains are defined in `def-integral-domain` (chapter 5), where the
  book first cancels a factor; chapter 7 and appendix A recall them. Content and
  primitive part are defined in chapter 11, and McCallum's squarefree
  basis there too (chapter 10 points forward to it).

## Building

```bash
make html    # renders and runs every check
make pdf
make lean
```

To render one chapter while writing it:
`QUARTO_PYTHON=$PWD/.venv/bin/python quarto render chapters/NN-name.qmd --to html`.
Solutions render through `chapters/solutions.qmd`, which includes them.
