"""Maxima code shown in chapter 1, kept here so that the chapter and its
solutions run the same definitions."""

# Real roots found with solve, sample points (each root, a dyadic rational
# between consecutive roots, an integer beyond each end) and a sign table.
CH1_CODE = r"""real_roots(ps) := sort(unique(sublist(
    flatten(map(lambda([p], map(rhs, solve(p = 0, x))), ps)),
    lambda([r], freeof(%i, r)))), lambda([u, v], is(u < v)))$
rational_between(a, b) := block([q : 1, c],
    do (c : (floor(a*q) + 1)/q,
        if is(c < b) then return(c),
        q : 2*q))$
sample_points(rs) := if rs = [] then [0] else
    block([pts : [floor(first(rs)) - 1]],
      for i thru length(rs) do (
        pts : endcons(rs[i], pts),
        if i < length(rs) then
          pts : endcons(rational_between(rs[i], rs[i + 1]), pts)),
      endcons(ceiling(last(rs)) + 1, pts))$
sign_at(p, t) := signum(subst(x = t, p))$
sign_table(ps, pts) := apply(matrix, makelist(
    cons(t, map(lambda([p], sign_at(p, t)), ps)), t, pts))$"""
