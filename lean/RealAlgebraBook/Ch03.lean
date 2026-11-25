import Mathlib
import TauCeti.Algebra.Polynomial.Sturm.OneSided

/-!
# Chapter 3: Counting real roots

The book's Sturm and Sturm–Tarski theorems evaluate the variations `V(a)` and `V(b)` of the Sturm
sequence at endpoints that are not roots of `f`. TauCeti's Sturm–Tarski theorem
(`TauCeti.Sturm.sum_sign_sturmSeq_Ioo`) instead uses one-sided variations, just to the right of
`a` and just to the left of `b`, and allows any endpoints. `sturmSeq_one_sided` shows that the two
agree when the endpoint is not a root of `f`; the book's statements follow. The Sturm sequence is
Mathlib's `Polynomial.sturmSeq`, which matches `def-sturm-sequence`, and `V(t)` is
`TauCeti.Sturm.signVariationsAt`, which matches `def-sign-variations`.
-/

open Polynomial Set TauCeti.Sturm

namespace RealAlgebraBook.Ch03

/-- An alternating chain (in the book's terms, a Sturm sequence divided by its last term, as in
`lem-sturm-chain`) has the same variations at a point where its head does not vanish as just to
the right of the point. This is `lem-sturm-crossing` on the right-hand side. -/
theorem alt_right {ds : List ℝ[X]} (h : IsAlternating ds) {a : ℝ}
    (hfront : ∀ q, ds.head? = some q → q.eval a ≠ 0) :
    signVariationsRight ds a = signVariationsAt ds a := by
  obtain ⟨u, hau, hu⟩ := ds.exists_signs_right a
  obtain ⟨x, hax, hxu⟩ := exists_between hau
  have hx : x ∈ Ioo a u := ⟨hax, hxu⟩
  rw [← signVariationsAt_eq_right (fun q hq => hu q hq x hx)]
  refine h.signVariationsAt_eq x a
    (fun q hq => eval_ne_zero_of_sign_eq_derivSignRight (h.nonzero q hq) (hu q hq x hx))
    hfront (fun q hq hqa => ?_)
  rw [hu q hq x hx, derivSignRight_eq_sign_eval q hqa]

/-- `lem-sturm-crossing` on the left-hand side. -/
theorem alt_left {ds : List ℝ[X]} (h : IsAlternating ds) {a : ℝ}
    (hfront : ∀ q, ds.head? = some q → q.eval a ≠ 0) :
    signVariationsLeft ds a = signVariationsAt ds a := by
  obtain ⟨l, hla, hl⟩ := ds.exists_signs_left a
  obtain ⟨x, hlx, hxa⟩ := exists_between hla
  have hx : x ∈ Ioo l a := ⟨hlx, hxa⟩
  rw [← signVariationsAt_eq_left (fun q hq => hl q hq x hx)]
  refine h.signVariationsAt_eq x a
    (fun q hq => eval_ne_zero_of_sign_eq_derivSignLeft (h.nonzero q hq) (hl q hq x hx))
    hfront (fun q hq hqa => ?_)
  rw [hl q hq x hx, derivSignLeft_eq_sign_eval q hqa]

/-- At a point that is not a root of `f`, the one-sided variations of `sturmSeq f g` equal
its variations `V(a)` at the point. The proof divides the sequence by its last term, as in the
proof of `thm-sturm-tarski`. -/
theorem sturmSeq_one_sided {f : ℝ[X]} (g : ℝ[X]) {a : ℝ} (ha : f.eval a ≠ 0) :
    signVariationsRight (sturmSeq f g) a = signVariationsAt (sturmSeq f g) a ∧
      signVariationsLeft (sturmSeq f g) a = signVariationsAt (sturmSeq f g) a := by
  have hf : f ≠ 0 := by rintro rfl; simp at ha
  have hs := IsSignedRemainderSeq.sturmSeq f g
  have hne : sturmSeq f g ≠ [] := by rw [sturmSeq_cons hf]; simp
  obtain ⟨d, hd⟩ : ∃ d, (sturmSeq f g).getLast? = some d :=
    ⟨_, List.getLast?_eq_some_getLast hne⟩
  obtain ⟨ds, hmap, -, -, halt⟩ := hs.exists_isAlternating hd
  have hdf : d ∣ f := hs.last_dvd hd f (by rw [sturmSeq_cons hf]; simp)
  have hda : d.eval a ≠ 0 := by
    obtain ⟨e, rfl⟩ := hdf
    intro h0; apply ha; simp [h0]
  have hd0 : d ≠ 0 := by rintro rfl; simp at hda
  have hfront : ∀ q, ds.head? = some q → q.eval a ≠ 0 := by
    intro q hq
    have : (sturmSeq f g).head? = some (d * q) := by rw [hmap]; simp [hq]
    rw [sturmSeq_cons hf] at this
    have hfq : f = d * q := by simpa using this
    intro h0; apply ha; rw [hfq]; simp [h0]
  rw [hmap, signVariationsRight_map_mul _ hd0, signVariationsLeft_map_mul _ hd0,
    signVariationsAt_map_mul _ hda]
  exact ⟨alt_right halt hfront, alt_left halt hfront⟩

/-- `thm-sturm-tarski`: for `a < b` not roots of `f`, `V(a) - V(b)` for `Sturm(f, f' g)` is
the Tarski query `TaQ(g, f; a, b)` (`def-tarski-query`), the sum of the signs of `g` at the
distinct roots of `f` in `(a, b)`. -/
theorem sturm_tarski (f g : ℝ[X]) {a b : ℝ} (hab : a < b) (ha : f.eval a ≠ 0)
    (hb : f.eval b ≠ 0) :
    (signVariationsAt (sturmSeq f (derivative f * g)) a : ℤ) -
        signVariationsAt (sturmSeq f (derivative f * g)) b =
      ∑ r ∈ f.roots.toFinset with a < r ∧ r < b, (SignType.sign (g.eval r) : ℤ) := by
  rw [mul_comm, ← (sturmSeq_one_sided _ ha).1, ← (sturmSeq_one_sided _ hb).2]
  exact sum_sign_sturmSeq_Ioo f g hab

/-- `thm-sturm`: for a nonzero `f` and `a < b` not roots of `f`, `V(a) - V(b)` for the classical
Sturm sequence `Sturm(f, f')` is the number of distinct roots of `f` in `(a, b)`. The hypothesis
`f ≠ 0` is implied by `f.eval a ≠ 0`. -/
theorem sturm (f : ℝ[X]) {a b : ℝ} (hab : a < b) (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0) :
    (signVariationsAt (sturmSeq f (derivative f)) a : ℤ) -
        signVariationsAt (sturmSeq f (derivative f)) b =
      (f.roots.toFinset.filter fun r => a < r ∧ r < b).card := by
  rw [← (sturmSeq_one_sided _ ha).1, ← (sturmSeq_one_sided _ hb).2]
  exact card_roots_toFinset_Ioo f hab

/-- `lem-sign-at-root`: if `(a, b)` contains exactly one root `c` of `f`, and `a`, `b` are not
roots, then `V(a) - V(b)` for `Sturm(f, f' g)` is the sign of `g(c)`. -/
theorem sign_at_root (f g : ℝ[X]) {a b c : ℝ} (hab : a < b) (ha : f.eval a ≠ 0)
    (hb : f.eval b ≠ 0) (hc : c ∈ Ioo a b) (hfc : f.eval c = 0)
    (hone : ∀ r ∈ Ioo a b, f.eval r = 0 → r = c) :
    (signVariationsAt (sturmSeq f (derivative f * g)) a : ℤ) -
        signVariationsAt (sturmSeq f (derivative f * g)) b = SignType.sign (g.eval c) := by
  have hf : f ≠ 0 := by rintro rfl; simp at ha
  rw [sturm_tarski f g hab ha hb]
  have : f.roots.toFinset.filter (fun r => a < r ∧ r < b) = {c} := by
    ext r
    simp only [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hf, IsRoot.def,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h0, h1, h2⟩; exact hone r ⟨h1, h2⟩ h0
    · rintro rfl; exact ⟨hfc, hc.1, hc.2⟩
  rw [this, Finset.sum_singleton]

/-- `thm-descartes`, the inequality: the number of positive roots counted with multiplicity is at
most the number of sign variations of the coefficients. This is Mathlib's theorem, restated. -/
theorem descartes (f : ℝ[X]) : f.roots.countP (0 < ·) ≤ f.signVariations :=
  roots_countP_pos_le_signVariations f

end RealAlgebraBook.Ch03
