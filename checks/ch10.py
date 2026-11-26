"""Helpers for chapters 10 to 12 and appendix B: cylindrical decompositions
of the plane.

The Maxima code the chapters run lives in ``checks/cad_plane.mac``; the
chapters display sections of it with ``show_mac``. The functions here give
an independent second opinion in Python: the projection with SymPy, and the
number of cells in each stack with mpmath roots at 60 digits.
"""

import os
import re

import mpmath
import sympy as sp
from IPython.display import Markdown, display

from checks import maxima
from checks.ch03 import distinct_real_roots as exact_real_roots
from checks.ch05 import disc, res

MAC_FILE = os.path.join(os.path.dirname(__file__), "cad_plane.mac")
N_FILE = os.path.join(os.path.dirname(__file__), "cad_n.mac")
CAD_LOAD = 'load("checks/cad_plane.mac")$'
N_LOAD = CAD_LOAD + '\nload("checks/cad_n.mac")$'

x, y = sp.symbols("x y", real=True)


def mac_section(name, path=MAC_FILE):
    """The text of the section ``/* [name] */`` of a .mac file."""
    text = open(path).read()
    parts = re.split(r"/\* \[(\w+)\] \*/\n", text)
    sections = dict(zip(parts[1::2], parts[2::2]))
    return sections[name].strip()


def show_mac(*names, path=MAC_FILE):
    """Display sections of a .mac file (cad_plane.mac by default) as one
    Maxima listing."""
    body = "\n\n".join(mac_section(n, path) for n in names)
    display(Markdown(f"```maxima\n{body}\n```"))


def mx(expr, setup=""):
    """Evaluate ``expr`` in Maxima with cad_plane.mac and cad_n.mac
    loaded."""
    return maxima(expr, setup=N_LOAD.replace("\n", " ") + setup)


def normalise(p, x=x, y=y):
    """Primitive part of an integer polynomial, sign fixed so that the
    leading coefficient (in the lexicographic order y > x) is positive."""
    poly = sp.Poly(p, y, x)
    _, prim = poly.primitive()
    if prim.LC() < 0:
        prim = -prim
    return prim.as_expr()


def irreducible_factors(p, x=x, y=y):
    """The non-constant irreducible factors of p over Q, normalised."""
    if sp.expand(p) == 0:
        return []
    _, facs = sp.factor_list(sp.expand(p), x, y)
    return [normalise(f, x, y) for f, _ in facs if sp.Poly(f, x, y).total_degree() > 0]


def projection(fs, x=x, y=y):
    """The projection of def-projection-plane, computed in Python with the
    book's resultant and discriminant (checks.ch05), never with a built-in
    resultant.

    Returns (basis, projection factors), each a set of normalised
    polynomials. Chapter 14 calls it with its own symbols x and y."""
    facs = set()
    for f in fs:
        facs.update(irreducible_factors(f, x, y))
    basis = {f for f in facs if sp.degree(f, y) > 0}
    proj = [f for f in facs if sp.degree(f, y) == 0]
    blist = sorted(basis, key=sp.default_sort_key)
    for f in blist:
        proj += [c for c in sp.Poly(f, y).all_coeffs() if c != 0]
        if sp.degree(f, y) > 1:
            proj.append(disc(f, y))
    for i, f in enumerate(blist):
        for g in blist[i + 1:]:
            proj.append(res(f, g, y))
    out = set()
    for p in proj:
        out.update(irreducible_factors(p, x, y))
    return basis, out


def base_points(factors, x=x):
    """Sorted exact real roots of the projection factors."""
    roots = set()
    for p in factors:
        if sp.expand(p).has(x):
            roots.update(exact_real_roots(p, x))
    return sorted(roots, key=lambda r: sp.N(r, 50))


def base_samples(points):
    """Sample points of the cells of the line cut out by sorted points:
    the points themselves and rationals between them."""
    if not points:
        return [sp.Integer(0)]
    out = [sp.floor(points[0]) - 1]
    for i, r in enumerate(points):
        out.append(r)
        if i + 1 < len(points):
            out.append(sp.nsimplify((sp.N(r, 30) + sp.N(points[i + 1], 30)) / 2,
                                    rational=True, tolerance=1e-6))
    out.append(sp.ceiling(points[-1]) + 1)
    return out


def distinct_real_roots(poly_y, digits=60, tol=mpmath.mpf(10) ** -30):
    """Distinct real roots of a polynomial in y with exact algebraic
    coefficients, found numerically at ``digits`` digits and clustered at
    ``tol``. A second opinion only: chapter 10 and appendix B explain what
    makes such a computation trustworthy."""
    with mpmath.workdps(digits):
        coeffs = [mpmath.mpmathify(sp.N(c, digits)) for c in sp.Poly(poly_y, y).all_coeffs()]
        while coeffs and abs(coeffs[0]) < tol:
            coeffs = coeffs[1:]
        if len(coeffs) <= 1:
            return []
        roots = mpmath.polyroots(coeffs, maxsteps=500, extraprec=4 * digits)
        real = sorted(mpmath.re(r) for r in roots if abs(mpmath.im(r)) < tol)
        out = []
        for r in real:
            if not out or r - out[-1] > tol:
                out.append(r)
        return out


def stack_sizes(fs):
    """Number of cells in the stack over each base cell, independently of
    the Maxima code."""
    basis, factors = projection(fs)
    samples = base_samples(base_points(factors))
    sizes = []
    for a in samples:
        found = []
        for f in basis:
            found += distinct_real_roots(sp.expand(f.subs(x, a)))
        found.sort()
        merged = []
        for r in found:
            if not merged or r - merged[-1] > mpmath.mpf(10) ** -30:
                merged.append(r)
        sizes.append(2 * len(merged) + 1)
    return sizes


def lift_counts(levels, variables):
    """Count the cells of a CAD level by level, lifting exact sample
    points with SymPy. ``levels[k]`` lists the polynomials whose roots cut
    the lines over level k; every sample coordinate must come out rational
    or a root that SymPy can substitute (as in the examples of chapter 11).
    Returns the number of cells at each level."""
    samples = [()]
    counts = []
    for k, polys in enumerate(levels):
        v = variables[k]
        new = []
        for s in samples:
            sub = dict(zip(variables[:k], s))
            roots = set()
            for p in polys:
                q = sp.Poly(sp.expand(sp.sympify(p).subs(sub)), v)
                if q.degree() > 0:
                    roots.update(sp.real_roots(q))
            roots = sorted(roots, key=lambda r: float(r))
            new += [s + (b,) for b in base_samples(roots)]
        samples = new
        counts.append(len(samples))
    return counts
