"""Helpers for the hidden checks of chapter 8 and its solutions.

The principal subresultant coefficients come from checks.ch06, which
computes them straight from their definition as determinants, so the
checks do not depend on how a library normalises its subresultant
sequences.
"""

import sympy as sp

from checks.ch03 import distinct_real_roots  # noqa: F401  (f, y): the sorted distinct real roots
from checks.ch06 import psc  # noqa: F401


def distinct_complex_count(f, y):
    """Number of distinct complex roots of a univariate polynomial."""
    return sp.degree(sp.quo(f, sp.gcd(f, sp.diff(f, y)), y), y)


def gcd_degree(f, g, y):
    """Degree of the greatest common divisor of two univariate polynomials."""
    return sp.degree(sp.gcd(f, g), y)
