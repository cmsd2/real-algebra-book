import Mathlib

/-!
# Chapter 12: Quantifier elimination

Machine-checked versions of results chapter 12 proves by hand, each named
by its label in the chapter's .qmd file.
-/

namespace RealAlgebraBook.Ch12

/-- `thm-decide-sentence`, existential case, in abstract form: if every
point lies in a cell (`cell x`), each cell has a sample point `s i` lying
in it, and the predicate `P` has the same truth value at any two points of
one cell (it is truth-invariant), then `P` holds somewhere exactly when it
holds at some sample point. -/
theorem exists_iff_exists_sample {α ι : Type*} (cell : α → ι) (s : ι → α)
    (hs : ∀ i, cell (s i) = i) (P : α → Prop)
    (hP : ∀ x y, cell x = cell y → (P x ↔ P y)) :
    (∃ x, P x) ↔ ∃ i, P (s i) := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨cell x, (hP _ _ (hs (cell x))).mpr hx⟩
  · rintro ⟨i, hi⟩
    exact ⟨s i, hi⟩

/-- `thm-decide-sentence`, universal case: under the same hypotheses, `P`
holds everywhere exactly when it holds at every sample point. -/
theorem forall_iff_forall_sample {α ι : Type*} (cell : α → ι) (s : ι → α)
    (hs : ∀ i, cell (s i) = i) (P : α → Prop)
    (hP : ∀ x y, cell x = cell y → (P x ↔ P y)) :
    (∀ x, P x) ↔ ∀ i, P (s i) := by
  constructor
  · intro h i
    exact h (s i)
  · intro h x
    exact (hP _ _ (hs (cell x))).mp (h (cell x))

/-- `exm-qe-disc-line`: eliminating the quantifier from
`∃ y, x² + y² < 1 ∧ y > x` gives `x > -1 ∧ (x < 0 ∨ 2x² < 1)`, that is,
`-1 < x < 1/√2`. -/
theorem disc_line (x : ℝ) :
    (∃ y : ℝ, x ^ 2 + y ^ 2 < 1 ∧ y > x) ↔ (-1 < x ∧ (x < 0 ∨ 2 * x ^ 2 < 1)) := by
  constructor
  · rintro ⟨y, h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    rcases lt_or_ge x 0 with hx | hx
    · exact Or.inl hx
    · right
      nlinarith
  · rintro ⟨h1, hx | hx⟩
    · exact ⟨0, by nlinarith, hx⟩
    · set d := (1 - 2 * x ^ 2) / 4 with hd
      have hd0 : 0 < d := by rw [hd]; linarith
      have hd1 : d ≤ 1 / 4 := by rw [hd]; nlinarith
      have hxa : x < 1 := by nlinarith
      refine ⟨x + d, ?_, by linarith⟩
      nlinarith [mul_pos hd0 hd0]

end RealAlgebraBook.Ch12
