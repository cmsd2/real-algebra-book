"""Helpers for the hidden checks of chapters 3 and 4 (real roots).

The functions here compute sign variations, Sturm sequences, Tarski queries
and isolating intervals with SymPy's exact rational arithmetic. They are an
independent implementation of what the chapters' Maxima code does, so the
checks compare two programs as well as checking the numbers in the text.

The Maxima source shown in the chapters also lives here, so that chapter 4
can reuse chapter 3's functions without printing them again.
"""

import sympy as sp
from IPython.display import Markdown, display
from maxima_tex import maxima_tex

x = sp.symbols("x", real=True)


def var(values):
    """Sign variations of a finite sequence of numbers, zeros dropped."""
    signs = [sp.sign(v) for v in values if v != 0]
    return sum(1 for s, t in zip(signs, signs[1:]) if s != t)


def sturm(f, g):
    """The Sturm sequence (h0, ..., hk) of f and g: h0 = f, h1 = g and
    h_{i+1} = -rem(h_{i-1}, h_i), ending at the last nonzero term."""
    f, g = sp.expand(f), sp.expand(g)
    seq = [f] if g == 0 else [f, g]
    while len(seq) > 1:
        r = sp.expand(-sp.rem(seq[-2], seq[-1], x))
        if r == 0:
            break
        seq.append(r)
    return seq


def v_at(seq, a):
    """Sign variations of a sequence of polynomials at the number a."""
    return var([sp.expand(h).subs(x, a) for h in seq])


def sturm_count(f, a, b):
    """V(a) - V(b) for the classical Sturm sequence Sturm(f, f')."""
    s = sturm(f, sp.diff(f, x))
    return v_at(s, a) - v_at(s, b)


def sturm_tarski(g, f, a, b):
    """V(a) - V(b) for Sturm(f, f' g)."""
    s = sturm(f, sp.expand(sp.diff(f, x) * g))
    return v_at(s, a) - v_at(s, b)


def distinct_real_roots(f):
    """The distinct real roots of f, as exact SymPy numbers, in increasing order."""
    return sorted(set(sp.real_roots(sp.Poly(f, x))), key=lambda r: float(r))


def sign_at(g, r):
    """The sign of g at an exact real algebraic number r, decided exactly.

    g(r) = 0 exactly when the minimal polynomial of r divides g; otherwise
    60 significant digits settle the sign."""
    g = sp.expand(g)
    m = sp.minimal_polynomial(r, x)
    if sp.rem(g, m, x) == 0:
        return 0
    value = sp.N(g.subs(x, r), 60)
    if abs(value) < sp.Float("1e-40"):
        raise ValueError(f"cannot decide the sign of {g} at {r}")
    return int(sp.sign(value))


def taq(g, f, a, b):
    """The Tarski query TaQ(g, f; a, b) computed from the roots themselves."""
    return sum(sign_at(g, r) for r in distinct_real_roots(f) if a < r < b)


def cauchy_bound(f):
    """1 + max |a_i / a_n| over i < n."""
    p = sp.Poly(f, x)
    cs = p.all_coeffs()
    lead = cs[0]
    return 1 + max(abs(sp.Rational(c) / lead) for c in cs[1:])


def split_point(f, u, v):
    """The midpoint of (u, v), or the first of (u+v)/2 + (v-u)/2^(j+2)
    that is not a root of f."""
    m, j = (u + v) / 2, 0
    while f.subs(x, m) == 0:
        m = (u + v) / 2 + (v - u) / 2 ** (j + 2)
        j += 1
    return m


def isolate(f):
    """Isolating intervals for the real roots of f by bisection with Sturm counts."""
    s = sturm(f, sp.diff(f, x))
    b = cauchy_bound(f)
    todo, out = [(-b, b)], []
    while todo:
        u, v = todo.pop(0)
        n = v_at(s, u) - v_at(s, v)
        if n == 1:
            out.append((u, v))
        elif n > 1:
            m = split_point(f, u, v)
            todo[:0] = [(u, m), (m, v)]
    return out


def maxima_show_after(prelude, setup, expr):
    """Like ``checks.show.maxima_show``, but run ``prelude`` first without
    printing it: the listing shows only ``setup`` and ``expr``."""
    lines = setup.strip().splitlines() if setup.strip() else []
    listing = "\n".join(lines + [expr.strip() + ";"])
    display(Markdown(f"```maxima\n{listing}\n```"))
    tex = maxima_tex(expr, setup=prelude + "\n" + setup)
    display(Markdown(f"$$ {tex} $$"))


# Maxima code shown in chapter 3. Each block is a setup string for
# maxima_show; the polynomials are in the variable x.
STURM_CODE = r"""sturm_seq(f, g) := block([s : [f, g], r],
  if g = 0 then return([f]),
  do (r : expand(-remainder(s[length(s) - 1], last(s), x)),
      if r = 0 then return(s),
      s : endcons(r, s)))$
var_count(l) := block([nz : delete(0, l), n : 0],
  for i thru length(nz) - 1 do
    if nz[i] * nz[i + 1] < 0 then n : n + 1,
  n)$
v_at(s, a) := var_count(map(lambda([h], subst(x = a, h)), s))$"""

ISOLATE_CODE = r"""cauchy_bound(f) := block([n : hipow(f, x)],
  1 + lmax(makelist(abs(coeff(f, x, i) / coeff(f, x, n)),
                    i, 0, n - 1)))$
split_point(f, u, v) := block([j : 0, m : (u + v)/2],
  while subst(x = m, f) = 0 do (
    m : (u + v)/2 + (v - u)/2^(j + 2),
    j : j + 1),
  m)$
isolate(f) := block([s, b, todo, out : [], uv, n, m],
  s : sturm_seq(f, diff(f, x)),
  b : cauchy_bound(f),
  todo : [[-b, b]],
  while todo # [] do (
    uv : first(todo), todo : rest(todo),
    n : v_at(s, uv[1]) - v_at(s, uv[2]),
    if n = 1 then out : endcons(uv, out)
    elseif n > 1 then (
      m : split_point(f, uv[1], uv[2]),
      todo : append([[uv[1], m], [m, uv[2]]], todo))),
  out)$"""

REFINE_CODE = r"""refine(f, u, v, n) := block([m],
  thru n do (
    m : (u + v)/2,
    if subst(x = m, f) = 0 then (u : m, v : m)
    elseif subst(x = u, f) * subst(x = m, f) < 0
      then v : m
    else u : m),
  [u, v])$"""

SIGN_CODE = r"""sign_at_root(g, f, u, v) := block(
  [s : sturm_seq(f, expand(diff(f, x) * g))],
  v_at(s, u) - v_at(s, v))$"""
