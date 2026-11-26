"""A small cylindrical algebraic decomposition of the plane, for the hidden
checks of chapter 14.

It is a second opinion on the cell counts and sample points the chapter
computes by hand, written independently of the chapter's Maxima code. The
projection is that of def-projection-plane, computed by
`checks.ch10.projection` with the book's resultant. Roots of the projection
must be rational, which holds for the examples in the chapter; the roots
over each sample point are found exactly by SymPy.
"""

import sympy as sp

from checks.ch03 import distinct_real_roots
from checks.ch10 import irreducible_factors
from checks.ch10 import projection as plane_projection


def projection(polys, x, y):
    """Irreducible factors in x alone of the projection of `polys`, sorted."""
    _, factors = plane_projection(polys, x, y)
    return sorted(factors, key=sp.default_sort_key)


def _sorted_roots(polys, v):
    roots = set()
    for p in polys:
        p = sp.expand(p)
        if p == 0 or not p.has(v):
            continue
        roots.update(distinct_real_roots(p, v))
    return sorted(roots, key=lambda r: sp.N(r, 50))


def _between(a, b):
    """A dyadic rational strictly between a and b (a < b), as chapter 1's
    `rational_between` chooses it."""
    q = 1
    while True:
        c = sp.Rational(sp.floor(a * q) + 1, q)
        if c < b:
            return c
        q *= 2


def line_cells(roots):
    """Cells of the decomposition of the line by sorted roots: (kind, sample)."""
    if not roots:
        return [("interval", sp.Integer(0))]
    cells = [("interval", sp.floor(roots[0]) - 1)]
    for i, r in enumerate(roots):
        cells.append(("point", r))
        if i + 1 < len(roots):
            cells.append(("interval", _between(r, roots[i + 1])))
    cells.append(("interval", sp.ceiling(roots[-1]) + 1))
    return cells


def cad_plane(polys, x, y):
    """Cells of a CAD of the plane sign-invariant for `polys`.

    Each cell is a tuple (x kind, x sample, y kind, y sample)."""
    base_roots = _sorted_roots(projection(polys, x, y), x)
    for r in base_roots:
        if not r.is_rational:
            raise ValueError(f"irrational projection root {r}")
    with_y = {f for p in polys for f in irreducible_factors(p, x, y) if f.has(y)}
    cells = []
    for xkind, a in line_cells(base_roots):
        ys = _sorted_roots([f.subs(x, a) for f in with_y], y)
        for ykind, b in line_cells(ys):
            cells.append((xkind, a, ykind, b))
    return cells


def stack_sizes(cells):
    """Number of cells over each base cell, read off a list of cells from
    `cad_plane` (unlike `checks.ch10.stack_sizes`, which takes the
    polynomials)."""
    sizes = []
    last = None
    for c in cells:
        if c[:2] != last:
            sizes.append(0)
            last = c[:2]
        sizes[-1] += 1
    return sizes
