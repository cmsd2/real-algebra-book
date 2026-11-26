import Mathlib

/-!
# Chapter 8: Projection and semi-algebraic sets

Machine-checked versions of results chapter 8 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch08

open Polynomial Set

/-- `thm-proj-circle-shadow`: the shadow of the unit circle on the
`x`-axis is the closed interval `[-1, 1]`. -/
theorem circle_shadow :
    {x : ℝ | ∃ y : ℝ, x ^ 2 + y ^ 2 = 1} = Icc (-1) 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc]
  constructor
  · rintro ⟨y, hy⟩
    have hx : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
    constructor <;> nlinarith [sq_nonneg (x + 1), sq_nonneg (x - 1)]
  · rintro ⟨h1, h2⟩
    have h : 0 ≤ 1 - x ^ 2 := by nlinarith
    exact ⟨Real.sqrt (1 - x ^ 2), by rw [Real.sq_sqrt h]; ring⟩

/-- `thm-proj-shadow-not-algebraic`: no finite set of real polynomials in
one variable has `[-1, 1]` as its set of common zeros. If one of them is
nonzero its zero set is finite; if all are zero, they vanish everywhere. -/
theorem shadow_not_algebraic (F : Finset ℝ[X]) :
    {x : ℝ | ∀ f ∈ F, f.eval x = 0} ≠ Icc (-1) 1 := by
  intro hF
  by_cases h : ∃ f ∈ F, f ≠ 0
  · obtain ⟨f, hf, hf0⟩ := h
    have hsub : Icc (-1 : ℝ) 1 ⊆ (f.rootSet ℝ : Set ℝ) := by
      intro x hx
      rw [← hF] at hx
      rw [mem_rootSet]
      exact ⟨hf0, by simpa using hx f hf⟩
    have hfin : (Icc (-1 : ℝ) 1).Finite := (f.rootSet_finite ℝ).subset hsub
    exact (Icc_infinite (by norm_num : (-1 : ℝ) < 1)) hfin
  · simp only [not_exists, not_and, not_not] at h
    have h2 : (2 : ℝ) ∈ {x : ℝ | ∀ f ∈ F, f.eval x = 0} := by
      intro f hf
      simp [h f hf]
    rw [hF] at h2
    norm_num at h2

/-- `thm-proj-intervals-connected`: a nonempty set of real numbers is
path-connected (`def-connected`) if and only if it is an interval, that
is, it contains every number between two of its members. -/
theorem isPathConnected_iff_interval {s : Set ℝ} (hs : s.Nonempty) :
    IsPathConnected s ↔ s.OrdConnected := by
  constructor
  · intro h
    exact isPreconnected_iff_ordConnected.mp h.isConnected.isPreconnected
  · intro h
    exact (convex_iff_ordConnected.mpr h).isPathConnected hs

/-- `lem-proj-locally-constant`: a locally constant function on a
connected set is constant. Mathlib states it for preconnected sets, and a
path-connected set is preconnected. -/
theorem locally_constant_const {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPathConnected s) (k : s → ℤ) (hk : IsLocallyConstant k)
    (a b : s) : k a = k b := by
  have : PreconnectedSpace s :=
    Subtype.preconnectedSpace hs.isConnected.isPreconnected
  exact hk.apply_eq_of_preconnectedSpace a b

/-- `lem-proj-ivt-connected`: a continuous real function on a connected
set takes every value between two of its values. -/
theorem ivt_connected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPathConnected s) {g : X → ℝ} (hg : ContinuousOn g s)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) {L : ℝ} (h1 : g a ≤ L) (h2 : L ≤ g b) :
    ∃ c ∈ s, g c = L :=
  hs.isConnected.isPreconnected.intermediate_value₂ ha hb hg continuousOn_const h1 h2
    |>.imp fun _ h => ⟨h.1, h.2⟩

/-- `exm-proj-quadratic-qe`: the formula `∃ y, y² + b y + c = 0` is
equivalent to the quantifier-free formula `b² - 4c ≥ 0`. -/
theorem exists_root_quadratic_iff (b c : ℝ) :
    (∃ y : ℝ, y ^ 2 + b * y + c = 0) ↔ 0 ≤ b ^ 2 - 4 * c := by
  constructor
  · rintro ⟨y, hy⟩
    nlinarith [sq_nonneg (2 * y + b)]
  · intro h
    refine ⟨(-b + Real.sqrt (b ^ 2 - 4 * c)) / 2, ?_⟩
    have hs := Real.sq_sqrt h
    nlinarith [hs]

end RealAlgebraBook.Ch08
