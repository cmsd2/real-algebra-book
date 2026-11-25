"""Helpers for the hidden checks of chapters 12 and 13: principal values of
the complex logarithm and argument, and the unwinding number.

The floating-point versions use Python's `cmath`, which follows the C99
conventions (principal argument in [-pi, pi], signed zeros). The exact
versions use SymPy, whose `log` and `arg` are the principal branches with
the argument in (-pi, pi].
"""

import math

import sympy as sp


def unwinding(z):
    """The unwinding number K(z) = ceil((Im z - pi) / (2 pi)) of a number z."""
    return math.ceil((complex(z).imag - math.pi) / (2 * math.pi))


def unwinding_exact(im_part):
    """K for an exact imaginary part, as a SymPy integer."""
    return sp.ceiling((sp.sympify(im_part) - sp.pi) / (2 * sp.pi))


def two_pi_i_multiple(value, tol=1e-12):
    """The integer k with value = 2 pi i k, or None if value is not such a
    multiple to within tol."""
    value = complex(value)
    k = round(value.imag / (2 * math.pi))
    if abs(value - 2j * math.pi * k) > tol:
        return None
    return k


def exact_multiple(expr, digits=50):
    """For an exact SymPy number expr equal to 2 pi i k, return k.

    The number is evaluated to `digits` significant digits; a value that is
    not within 10^(-30) of such a multiple raises.
    """
    v = sp.N(expr, digits)
    k = int(sp.Integer(round(float(sp.im(v) / (2 * sp.pi)))))
    if abs(sp.N(v - 2 * sp.pi * sp.I * k, digits)) > sp.Float("1e-30"):
        raise AssertionError(f"{expr} is not a multiple of 2 pi i")
    return k
