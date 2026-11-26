"""Helpers for the hidden checks of chapter 7: subresultants built from the
book's definitions (def-subresultant, def-psc)."""

import sympy as sp

from checks.ch05 import coeff as coeff_of, degree_in, row_matrix, shifted_rows


def psc(f, g, y, j):
    """psc_j(f, g): determinant of the first m + n - 2j columns of the j-th
    subresultant matrix, for 0 <= j < min(deg f, deg g) (def-psc). Either
    polynomial may have the larger degree."""
    m, n = degree_in(f, y), degree_in(g, y)
    if not 0 <= j < min(m, n):
        raise ValueError("psc_j needs 0 <= j < min(deg f, deg g)")
    N = m + n
    M = row_matrix(shifted_rows(f, g, y, j), y, [N - j - c for c in range(1, N - 2 * j + 1)])
    return sp.expand(M.det(method="berkowitz"))


def subres(f, g, y, j):
    """S_j(f, g) = sum over k <= j of the minor on the first m + n - 2j - 1
    columns and the column of y^k, times y^k, for 0 <= j < min(m, n)."""
    m, n = degree_in(f, y), degree_in(g, y)
    if not 0 <= j < min(m, n):
        raise ValueError("S_j needs 0 <= j < min(deg f, deg g)")
    N = m + n
    top = [N - j - c for c in range(1, N - 2 * j)]
    rows = shifted_rows(f, g, y, j)
    return sp.expand(
        sum(row_matrix(rows, y, top + [k]).det(method="berkowitz") * y**k for k in range(j + 1))
    )


def prem(a, b, y):
    """Pseudo-remainder: rem(lc(b)^(deg a - deg b + 1) a, b)."""
    da, db = degree_in(a, y), degree_in(b, y)
    lb = sp.Poly(b, y).LC()
    return sp.expand(sp.rem(sp.expand(lb ** (da - db + 1) * a), b, y))


def chain(f, g, y):
    """The subresultant chain S_m, ..., S_0 of f and g with deg f = m > n =
    deg g, with the conventions of thm-subresultant-chain, as a dict j -> S_j."""
    m, n = degree_in(f, y), degree_in(g, y)
    S = {m: sp.expand(f), m - 1: sp.expand(g)}
    for j in range(n + 1, m - 1):
        S[j] = sp.Integer(0)
    S[n] = sp.expand(sp.Poly(g, y).LC() ** (m - n - 1) * g)
    for j in range(n):
        S[j] = subres(f, g, y, j)
    return S


def nominal_coeffs(S, y):
    """R_j for the chain S (a dict j -> S_j): R_top = 1, and otherwise the
    coefficient of y^j in S_j."""
    top = max(S)
    return {j: (sp.Integer(1) if j == top else coeff_of(S[j], y, j)) for j in S}


def chain_relations_hold(f, g, y):
    """Check every relation of thm-subresultant-chain on the chain of f, g.

    Returns the number of relations checked; raises AssertionError on a
    failure."""
    S = chain(f, g, y)
    R = nominal_coeffs(S, y)
    top = max(S)
    checked = 0
    for j in range(1, top):
        if S[j + 1] == 0 or degree_in(S[j + 1], y) != j + 1:
            continue  # S_{j+1} must be regular
        if S[j] == 0:
            continue
        r = degree_in(S[j], y)
        if r == j:
            lhs = sp.expand((-R[j + 1]) ** 2 * S[j - 1])
            assert lhs == prem(S[j + 1], S[j], y), ("regular", j)
            checked += 1
        else:
            for k in range(r + 1, j):
                assert S[k] == 0, ("gap", j, k)
                checked += 1
            assert sp.expand(R[j + 1] ** (j - r) * S[r]) == sp.expand(
                coeff_of(S[j], y, r) ** (j - r) * S[j]
            ), ("similar", j)
            checked += 1
            if r >= 1:
                assert sp.expand((-R[j + 1]) ** (j - r + 2) * S[r - 1]) == prem(S[j + 1], S[j], y), (
                    "prem",
                    j,
                )
                checked += 1
    return checked


# The Maxima functions shown in chapter 7 (cf, smat, psc and sres), kept
# here so that later chapters can compare their own code with them.
CH7_CODE = r"""/* coefficient of y^k in h, zero for k < 0 */
cf(h, y, k) := if k < 0 then 0 else coeff(expand(h), y, k)$
/* rows y^(n-j-1) f, ..., f, y^(m-j-1) g, ..., g;
   column c holds the coefficients of y^ps[c] */
smat(f, g, y, j, ps) := block(
  [m : hipow(expand(f), y), n : hipow(expand(g), y)],
  genmatrix(lambda([i, c],
      if i <= n - j then cf(f, y, ps[c] - (n - j - i))
      else cf(g, y, ps[c] - (m + n - 2*j - i))),
    m + n - 2*j, length(ps)))$
psc(f, g, y, j) := block(
  [N : hipow(expand(f), y) + hipow(expand(g), y)],
  expand(determinant(smat(f, g, y, j,
    makelist(N - j - c, c, 1, N - 2*j)))))$
sres(f, g, y, j) := block(
  [N : hipow(expand(f), y) + hipow(expand(g), y), top],
  top : makelist(N - j - c, c, 1, N - 2*j - 1),
  expand(sum(determinant(smat(f, g, y, j,
    endcons(k, top))) * y^k, k, 0, j)))$"""
