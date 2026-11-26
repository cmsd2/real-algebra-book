import Mathlib
import RealAlgebraBook.Ch13

/-!
# Chapter 14: Deciding where identities hold

Machine-checked versions of results chapter 14 proves by hand, each named
by its label in the chapter's .qmd file. The regions where identities
hold are stated as sign conditions on the real and imaginary parts, as the
chapter's cell-by-cell method finds them.
-/

namespace RealAlgebraBook.Ch14

open Complex
open scoped Real

/-- `thm-proviso-real`, the key fact: the principal argument of a nonzero
real number is `0` or `π` according to its sign. -/
theorem arg_ofReal_eq_ite {t : ℝ} (ht : t ≠ 0) :
    arg (t : ℂ) = if 0 < t then 0 else π := by
  split_ifs with h
  · exact arg_ofReal_of_nonneg h.le
  · exact arg_ofReal_of_neg (lt_of_le_of_ne (not_lt.mp h) ht)

/-- `thm-proviso-real` for a product of two real factors: with principal
logarithms, `Log (a b) = Log a + Log b` for nonzero real `a`, `b` exactly
when `a` and `b` are not both negative. -/
theorem log_mul_ofReal_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log ((a : ℂ) * b) = log a + log b ↔ ¬(a < 0 ∧ b < 0) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  rw [RealAlgebraBook.Ch13.log_mul_eq_add_iff ha' hb']
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne ha with ha0 | ha0 <;> rcases lt_or_gt_of_ne hb with hb0 | hb0
  · rw [arg_ofReal_of_neg ha0, arg_ofReal_of_neg hb0]
    constructor
    · rintro ⟨_, h⟩; linarith
    · intro h; exact absurd ⟨ha0, hb0⟩ h
  · rw [arg_ofReal_of_neg ha0, arg_ofReal_of_nonneg hb0.le]
    constructor
    · rintro - ⟨_, h⟩; linarith
    · intro _; constructor <;> linarith
  · rw [arg_ofReal_of_nonneg ha0.le, arg_ofReal_of_neg hb0]
    constructor
    · rintro - ⟨h, _⟩; linarith
    · intro _; constructor <;> linarith
  · rw [arg_ofReal_of_nonneg ha0.le, arg_ofReal_of_nonneg hb0.le]
    constructor
    · rintro - ⟨h, _⟩; linarith
    · intro _; constructor <;> linarith

/-- The region of `exm-log-square` in terms of the argument and of the
coordinates: `-π/2 < Arg z ≤ π/2` exactly when `x > 0`, or `x = 0` and
`y > 0`. -/
theorem arg_mem_right_iff {z : ℂ} (hz : z ≠ 0) :
    (-(π / 2) < arg z ∧ arg z ≤ π / 2) ↔ (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have : |arg z| < π / 2 := abs_lt.mpr ⟨h1, h2⟩
      rcases abs_arg_lt_pi_div_two_iff.mp this with h | h
      · exact Or.inl h
      · exact absurd h hz
    · exact Or.inr (arg_eq_pi_div_two_iff.mp h2)
  · rintro (h | h)
    · have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
      exact ⟨(abs_lt.mp this).1, (abs_lt.mp this).2.le⟩
    · rw [arg_eq_pi_div_two_iff.mpr h]
      constructor <;> linarith [Real.pi_pos]

/-- `exm-log-square`: for `z ≠ 0`, `Log (z²) = 2 Log z` exactly when `x > 0`,
or `x = 0` and `y > 0`, the cells on which the chapter's test finds that the
identity holds. -/
theorem log_sq_eq_two_mul_log_iff {z : ℂ} (hz : z ≠ 0) :
    log (z ^ 2) = 2 * log z ↔ (0 < z.re ∨ (z.re = 0 ∧ 0 < z.im)) := by
  have h := RealAlgebraBook.Ch13.log_pow_eq_iff hz 2
  push_cast at h
  rw [h, ← arg_mem_right_iff hz]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- `exm-identities-inverse`: `Log (1/z) = -Log z` exactly when `z` is not on
the negative real axis `{y = 0, x < 0}`. (Mathlib sets `log 0 = 0`, so the
statement needs no hypothesis `z ≠ 0`.) -/
theorem log_inv_eq_neg_iff (z : ℂ) :
    log z⁻¹ = -log z ↔ ¬(z.im = 0 ∧ z.re < 0) := by
  rw [log_inv_eq_ite]
  constructor
  · intro h hc
    have hpi : arg z = π := arg_eq_pi_iff.mpr ⟨hc.2, hc.1⟩
    simp only [hpi, ite_true] at h
    -- `-conj (log z) = -log z` forces `Im (log z) = 0`, but it is `π`
    have him := congrArg Complex.im h
    simp only [neg_im, conj_im, neg_neg, log_im, hpi] at him
    linarith [Real.pi_pos]
  · intro h
    have hpi : arg z ≠ π := fun e => h ⟨(arg_eq_pi_iff.mp e).2, (arg_eq_pi_iff.mp e).1⟩
    simp only [hpi, ite_false]

end RealAlgebraBook.Ch14
