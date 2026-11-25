"""A small cylindrical algebraic decomposition of the plane, for the hidden
checks of chapter 13.

It is a second opinion on the cell counts and sample points the chapter
computes by hand, written independently of the chapter's Maxima code. The
projection takes the irreducible factors of the input, their coefficients
in y, their discriminants in y and their pairwise resultants in y. Roots of
the projection must be rational, which holds for the examples in the
chapter; the roots over each sample point are found exactly by SymPy.
"""

import sympy as sp


def _factors(polys, x, y):
    """Distinct irreducible non-constant factors, up to sign and constants."""
    out = []
    for p in polys:
        _, fl = sp.factor_list(sp.expand(p), x, y)
        for f, _ in fl:
            f = sp.Poly(f, x, y)
            if f.total_degree() == 0:
                continue
            f = sp.Poly(f.as_expr() / f.LC(), x, y)
            if not any(sp.simplify(f.as_expr() - g.as_expr()) == 0 for g in out):
                out.append(f)
    return [f.as_expr() for f in out]


def projection(polys, x, y):
    """Irreducible factors in x alone of the projection of `polys`."""
    fs = _factors(polys, x, y)
    with_y = [f for f in fs if f.has(y)]
    proj = [f for f in fs if not f.has(y)]
    for f in with_y:
        proj += [c for c in sp.Poly(f, y).all_coeffs()]
        if sp.degree(f, y) >= 2:
            proj.append(sp.discriminant(f, y))
    for i, f in enumerate(with_y):
        for g in with_y[i + 1:]:
            proj.append(sp.resultant(f, g, y))
    return [f for f in _factors(proj, x, y) if f.has(x)]


def _sorted_roots(polys, v):
    roots = set()
    for p in polys:
        p = sp.expand(p)
        if p == 0 or not p.has(v):
            continue
        roots.update(sp.real_roots(sp.Poly(p, v)))
    return sorted(roots, key=lambda r: sp.N(r, 50))


def _between(a, b):
    """A dyadic rational strictly between a and b (a < b)."""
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
    with_y = [f for f in _factors(polys, x, y) if f.has(y)]
    cells = []
    for xkind, a in line_cells(base_roots):
        ys = _sorted_roots([f.subs(x, a) for f in with_y], y)
        for ykind, b in line_cells(ys):
            cells.append((xkind, a, ykind, b))
    return cells


def stack_sizes(cells):
    sizes = []
    last = None
    for c in cells:
        if c[:2] != last:
            sizes.append(0)
            last = c[:2]
        sizes[-1] += 1
    return sizes
