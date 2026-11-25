import Mathlib

/-!
# Chapter 8: Continuity of roots and delineability

Machine-checked versions of results chapter 8 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch08

open Set Filter Topology

/-- `exm-del-parabola`: over `x > 0` the real roots of `y² - x` are
exactly `-√x` and `√x`, in that order. -/
theorem parabola_roots {x : ℝ} (hx : 0 < x) :
    {y : ℝ | y ^ 2 - x = 0} = {-Real.sqrt x, Real.sqrt x} ∧
      -Real.sqrt x < Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  refine ⟨?_, by linarith⟩
  ext y
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  constructor
  · intro h
    have : (y - Real.sqrt x) * (y + Real.sqrt x) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1
    · right; linarith
    · left; linarith
  · rintro (rfl | rfl) <;> nlinarith

/-- `exm-del-parabola`: the root `√x` of `y² - x` is a continuous
function of `x`, so its graph over `(0, ∞)` is a section
(`def-section-sector`). -/
theorem sqrt_branch_continuous : Continuous Real.sqrt := Real.continuous_sqrt

/-- `exr-ch8-order`: two continuous functions on a connected set that
never meet keep their order. This is why sections over a connected set
never cross (`thm-delineable-root-count`). -/
theorem order_preserved {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f g : X → ℝ} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) (hne : ∀ x ∈ s, f x ≠ g x)
    {a b : X} (ha : a ∈ s) (hb : b ∈ s) (hab : f a < g a) : f b < g b := by
  by_contra h
  have h' : g b ≤ f b := not_lt.mp h
  have hcont : ContinuousOn (fun x => g x - f x) s := hg.sub hf
  obtain ⟨c, hc, hc0⟩ :=
    hs.intermediate_value₂ ha hb (continuousOn_const (c := (0 : ℝ))) hcont
      (by linarith) (by linarith)
  exact hne c hc (by linarith)

/-- `thm-del-simple-root`, existence part: if `F (a, ·)` changes sign
across `[r - ε, r + ε]` and `F` is jointly continuous, then for every
`b` near `a` the function `F (b, ·)` has a root in `(r - ε, r + ε)`.
This is the intermediate value argument of the chapter's proof. -/
theorem root_persists {X : Type*} [TopologicalSpace X] {F : X × ℝ → ℝ}
    (hF : Continuous F) {a : X} {r ε : ℝ} (hε : 0 < ε)
    (hneg : F (a, r - ε) < 0) (hpos : 0 < F (a, r + ε)) :
    ∀ᶠ b in 𝓝 a, ∃ y ∈ Ioo (r - ε) (r + ε), F (b, y) = 0 := by
  have h1 : ∀ᶠ b in 𝓝 a, F (b, r - ε) < 0 :=
    ((hF.comp (continuous_id.prodMk continuous_const)).tendsto a).eventually
      (gt_mem_nhds hneg)
  have h2 : ∀ᶠ b in 𝓝 a, 0 < F (b, r + ε) :=
    ((hF.comp (continuous_id.prodMk continuous_const)).tendsto a).eventually
      (lt_mem_nhds hpos)
  filter_upwards [h1, h2] with b hb1 hb2
  have hle : r - ε ≤ r + ε := by linarith
  have hc : ContinuousOn (fun y => F (b, y)) (Icc (r - ε) (r + ε)) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Ioo hle hc ⟨hb1, hb2⟩
  exact ⟨y, hy, hy0⟩

end RealAlgebraBook.Ch08
