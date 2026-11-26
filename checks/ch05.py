"""Helpers for the hidden checks of chapter 5 and appendix A.

They build the Sylvester matrix exactly as the book defines it, so that the
checks test the book's definitions; SymPy's own `resultant` and Maxima's
`resultant` then serve as independent second opinions.
"""

from itertools import permutations

import sympy as sp

from checks.show import maxima_show_after


def degree_in(h, y):
    """Degree of `h` in `y`, with the zero polynomial given degree -1."""
    h = sp.expand(h)
    return -1 if h == 0 else sp.Poly(h, y).degree()


def coeff(h, y, k):
    """Coefficient of y^k in h (zero for k < 0 or k above the degree)."""
    if k < 0:
        return sp.Integer(0)
    return sp.expand(h).coeff(y, k)


def shifted_rows(f, g, y, j):
    """Rows of the j-th subresultant matrix: the shifts of f, then of g.

    Each row is a pair (polynomial, shift s), standing for y^s times the
    polynomial. For j = 0 these are the rows of the Sylvester matrix.
    """
    m, n = degree_in(f, y), degree_in(g, y)
    return [(f, n - j - i) for i in range(1, n - j + 1)] + [
        (g, m - j - i) for i in range(1, m - j + 1)
    ]


def row_matrix(rows, y, powers):
    """Matrix whose (r, c) entry is the coefficient of y^powers[c] in row r."""
    return sp.Matrix(
        len(rows), len(powers), lambda r, c: coeff(rows[r][0], y, powers[c] - rows[r][1])
    )


def sylvester(f, g, y):
    """The book's Sylvester matrix (def-sylvester): rows y^(n-1) f, ..., f,
    y^(m-1) g, ..., g in the basis y^(m+n-1), ..., 1."""
    N = degree_in(f, y) + degree_in(g, y)
    return row_matrix(shifted_rows(f, g, y, 0), y, list(range(N - 1, -1, -1)))


def res(f, g, y):
    """Res_y(f, g) as the determinant of the book's Sylvester matrix."""
    S = sylvester(f, g, y)
    return sp.expand(S.det(method="berkowitz")) if S.shape[0] else sp.Integer(1)


def combination(f, g, y):
    """Polynomials (u, v) with u f + v g = Res(f, g), read off the last row of
    the adjugate of the Sylvester matrix, as in thm-resultant-combination."""
    m, n = degree_in(f, y), degree_in(g, y)
    S = sylvester(f, g, y)
    c = S.adjugate(method="berkowitz")[S.shape[0] - 1, :]
    u = sum(sp.expand(c[i]) * y ** (n - 1 - i) for i in range(n))
    v = sum(sp.expand(c[n + i]) * y ** (m - 1 - i) for i in range(m))
    return sp.expand(u), sp.expand(v)


def disc(f, y):
    """disc_y(f) = (-1)^(m(m-1)/2) Res(f, f') / lc(f) (def-discriminant)."""
    m = degree_in(f, y)
    lc = sp.Poly(f, y).LC()
    return sp.factor(sp.cancel((-1) ** (m * (m - 1) // 2) * res(f, sp.diff(f, y), y) / lc))


def sign_of_perm(p):
    """Sign of a permutation of 0..n-1 given as a tuple, by counting inversions."""
    inv = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
    return -1 if inv % 2 else 1


def det_by_permutations(A):
    """The determinant straight from def-determinant: a sum over permutations."""
    n = A.shape[0]
    return sp.expand(
        sum(sign_of_perm(p) * sp.prod([A[i, p[i]] for i in range(n)]) for p in permutations(range(n)))
    )


# The Maxima functions shown in chapter 5 (cf, syl and res), kept here so
# that the hidden checks run exactly the code the reader sees, and so that
# later chapters can compute resultants with the same function.
CH5_CODE = r"""/* coefficient of y^k in h, zero for k < 0 */
cf(h, y, k) := if k < 0 then 0 else coeff(expand(h), y, k)$
syl(f, g, y) := block(
  [m : hipow(expand(f), y), n : hipow(expand(g), y)],
  genmatrix(lambda([i, j],
      if i <= n then cf(f, y, m + i - j)
      else cf(g, y, i - j)),
    m + n, m + n))$
res(f, g, y) := expand(determinant(syl(f, g, y)))$"""

# Chapters 5 and 6 call it by this name.
maxima_show_with = maxima_show_after


def upper_part(h, y, p):
    """h_{>p}: the terms of h of degree above p, divided by y^(p+1)."""
    h = sp.expand(h)
    top = max(degree_in(h, y), p)
    return sp.expand(sum(coeff(h, y, k) * y ** (k - p - 1) for k in range(p + 1, top + 1)))


def bezout_row(f, g, y, p):
    """beta_p = f_{>p} g - g_{>p} f of lem-res-bezoutian."""
    return sp.expand(upper_part(f, y, p) * g - upper_part(g, y, p) * f)


def bezoutian(f, g, y, s, t):
    """(f(s) g(t) - f(t) g(s)) / (s - t), computed by exact division."""
    num = sp.expand(f.subs(y, s) * g.subs(y, t) - f.subs(y, t) * g.subs(y, s))
    q, r = sp.div(sp.Poly(num, s, t), sp.Poly(s - t, s, t))
    assert r.is_zero, "s - t does not divide f(s) g(t) - f(t) g(s)"
    return sp.expand(q.as_expr())


def bezout_matrix(f, g, y):
    """Bez(f, g) of def-bezout-matrix: entry (i, j) is the coefficient of
    s^(m-i) t^(m-j) in the Bezoutian, with m = deg f."""
    s, t = sp.symbols("s_bez t_bez")
    m = degree_in(f, y)
    B = sp.Poly(bezoutian(f, sp.expand(g), y, s, t), s, t) if sp.expand(g) != 0 else None
    return sp.Matrix(m, m, lambda i, j: 0 if B is None else B.coeff_monomial(s ** (m - 1 - i) * t ** (m - 1 - j)))


def hybrid_bezout_matrix(f, g, y):
    """H(f, g) of cor-bezout-hybrid: rows 1..m-n of Bez(f, g) replaced by
    the coefficient vectors of g, y g, ..., y^(m-n-1) g."""
    m, n = degree_in(f, y), degree_in(g, y)
    H = bezout_matrix(f, g, y)
    for i in range(m - n):
        for j in range(m):
            H[i, j] = coeff(g, y, (m - 1 - j) - i)
    return H


def signature(M):
    """(rank, signature) of a real symmetric matrix, from the signs of its
    eigenvalues: the roots of the characteristic polynomial, counted with
    multiplicity, which are all real."""
    lam = sp.Symbol("lambda_sig")
    roots = sp.Poly(M.charpoly(lam).as_expr(), lam).real_roots()
    assert len(roots) == M.shape[0], "a symmetric matrix has only real eigenvalues"
    pos = sum(1 for r in roots if r > 0)
    neg = sum(1 for r in roots if r < 0)
    return pos + neg, pos - neg


# The Maxima function shown in the Bezout section of chapter 5.
BEZ_CODE = r"""bez(f, g, y) := block(
  [m : hipow(expand(f), y), s, t, B],
  B : ratsimp((subst(s, y, f) * subst(t, y, g)
               - subst(t, y, f) * subst(s, y, g)) / (s - t)),
  genmatrix(lambda([i, j],
      coeff(coeff(expand(B), s, m - i), t, m - j)),
    m, m))$"""


# The Maxima functions shown in the section on arithmetic with real
# algebraic numbers: polynomials in x whose roots are the sums and the
# products of the roots of f and g (thm-res-composed).
ALG_CODE = r"""sum_poly(f, g, y) := res(f, subst(x - y, y, g), y)$
prod_poly(f, g, y) :=
  res(f, expand(y^hipow(expand(g), y) * subst(x/y, y, g)), y)$"""
