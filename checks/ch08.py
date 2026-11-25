"""Helpers for the hidden checks of chapter 8 and its solutions.

The principal subresultant coefficients are computed here straight from
their definition as determinants, so the checks do not depend on how a
library normalises its subresultant sequences.
"""

import sympy as sp


def coeffs_desc(f, y):
    """Coefficients of ``f`` in ``y``, from the leading one down."""
    return sp.Poly(f, y).all_coeffs()


def psc(f, g, y, j):
    """The ``j``-th principal subresultant coefficient of ``f`` and ``g``
    with respect to ``y``, for ``0 <= j < min(deg f, deg g)``.

    It is the determinant of the square matrix formed by the first
    ``p + q - 2j`` columns of the matrix whose rows hold the coefficients
    of ``y^(q-j-1) f, ..., f, y^(p-j-1) g, ..., g``.
    """
    p, q = sp.degree(f, y), sp.degree(g, y)
    if not 0 <= j < min(p, q):
        raise ValueError("j out of range")
    width = p + q - j
    rows = []
    for shift, poly, count in ((0, f, q - j), (0, g, p - j)):
        cs = coeffs_desc(poly, y)
        for k in range(count):
            row = [0] * width
            for i, c in enumerate(cs):
                row[k + i] = c
            rows.append(row)
    m = sp.Matrix(rows)[:, : p + q - 2 * j]
    return sp.expand(m.det())


def distinct_real_roots(f, y):
    """Sorted distinct real roots of a univariate polynomial with exact
    coefficients."""
    return sorted(set(sp.real_roots(sp.Poly(f, y))), key=lambda r: float(r))


def distinct_complex_count(f, y):
    """Number of distinct complex roots of a univariate polynomial."""
    return sp.degree(sp.quo(f, sp.gcd(f, sp.diff(f, y)), y), y)


def gcd_degree(f, g, y):
    """Degree of the greatest common divisor of two univariate polynomials."""
    return sp.degree(sp.gcd(f, g), y)
