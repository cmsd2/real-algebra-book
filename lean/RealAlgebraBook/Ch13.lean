import Mathlib

/-!
# Chapter 13: Complex functions and their branch cuts

Machine-checked versions of results chapter 13 proves by hand, each named
by its label in the chapter's .qmd file. Mathlib's `Complex.log` and
`Complex.arg` are the principal logarithm and argument of the chapter,
with `arg` in `(-π, π]`, and `x ^ y` for complex `x`, `y` is the principal
power `exp (log x * y)` when `x ≠ 0`.
-/

namespace RealAlgebraBook.Ch13

open Complex
open scoped Real

/-- `def-unwinding-number`: the unwinding number `𝒦(z)`, the integer `k` with
`-π < Im z - 2πk ≤ π`. -/
noncomputable def unwinding (z : ℂ) : ℤ :=
  toIocDiv Real.two_pi_pos (-π) z.im

/-- `lem-cuts-unwinding`, part 1: `Im z - 2π 𝒦(z)` lies in `(-π, π]`. -/
theorem unwinding_mem (z : ℂ) :
    z.im - unwinding z * (2 * π) ∈ Set.Ioc (-π) π := by
  have h := sub_toIocDiv_zsmul_mem_Ioc Real.two_pi_pos (-π) z.im
  rw [zsmul_eq_mul] at h
  have e : -π + 2 * π = π := by ring
  rwa [e] at h

/-- `lem-cuts-unwinding`, part 1: `𝒦(z)` is the only integer with that property. -/
theorem unwinding_eq_iff (z : ℂ) (k : ℤ) :
    unwinding z = k ↔ z.im - k * (2 * π) ∈ Set.Ioc (-π) π := by
  have e : -π + 2 * π = π := by ring
  unfold unwinding
  rw [toIocDiv_eq_iff, zsmul_eq_mul, e]

/-- `def-unwinding-number` and `lem-cuts-unwinding`, part 2:
`Log (exp z) = z - 2πi 𝒦(z)`. -/
theorem log_exp_eq_sub_unwinding (z : ℂ) :
    log (exp z) = z - unwinding z * (2 * π * I) :=
  log_exp_eq_sub_toIocDiv z

/-- `lem-cuts-unwinding`, part 3: `𝒦(z) = 0` exactly when `-π < Im z ≤ π`. -/
theorem unwinding_eq_zero_iff (z : ℂ) :
    unwinding z = 0 ↔ -π < z.im ∧ z.im ≤ π := by
  rw [unwinding_eq_iff]
  simp

/-- `thm-log-product-unwinding`, part 1: for nonzero `z₁`, `z₂`,
`Log (z₁ z₂) = Log z₁ + Log z₂ - 2πi 𝒦(Log z₁ + Log z₂)`. -/
theorem log_mul_eq_unwinding {z₁ z₂ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    log (z₁ * z₂) = log z₁ + log z₂ - unwinding (log z₁ + log z₂) * (2 * π * I) := by
  rw [← log_exp_eq_sub_unwinding, exp_add, exp_log h₁, exp_log h₂]

/-- `thm-log-product-unwinding`, part 2: the product rule holds exactly when
`-π < Arg z₁ + Arg z₂ ≤ π`. -/
theorem log_mul_eq_add_iff {z₁ z₂ : ℂ} (h₁ : z₁ ≠ 0) (h₂ : z₂ ≠ 0) :
    log (z₁ * z₂) = log z₁ + log z₂ ↔ -π < arg z₁ + arg z₂ ∧ arg z₁ + arg z₂ ≤ π := by
  rw [log_mul_eq_add_log_iff h₁ h₂, Set.mem_Ioc]

/-- `thm-log-product-unwinding`, part 3: `Log (zⁿ) = n Log z - 2πi 𝒦(n Log z)`. -/
theorem log_pow_eq_unwinding {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    log (z ^ n) = n * log z - unwinding (n * log z) * (2 * π * I) := by
  rw [← log_exp_eq_sub_unwinding, exp_nat_mul, exp_log hz]

/-- `thm-log-product-unwinding`, part 3: `Log (zⁿ) = n Log z` exactly when
`-π < n Arg z ≤ π`. -/
theorem log_pow_eq_iff {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    log (z ^ n) = n * log z ↔ -π < n * arg z ∧ n * arg z ≤ π := by
  rw [log_pow_eq_unwinding hz, sub_eq_self, mul_eq_zero, Int.cast_eq_zero,
    unwinding_eq_zero_iff]
  have hne : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have him : ((n : ℂ) * log z).im = n * arg z := by
    simp [log_im]
  simp only [hne, or_false, him]

/-- `thm-power-unwinding`: for `z ≠ 0`,
`(z^a)^b = z^(ab) · exp(-2πi b 𝒦(a Log z))`. -/
theorem cpow_cpow_eq_unwinding {z : ℂ} (hz : z ≠ 0) (a b : ℂ) :
    (z ^ a) ^ b = z ^ (a * b) * exp (-(2 * π * I) * b * unwinding (a * log z)) := by
  have hza : z ^ a ≠ 0 := by
    rw [cpow_def_of_ne_zero hz]; exact exp_ne_zero _
  rw [cpow_def_of_ne_zero hza, cpow_def_of_ne_zero hz, cpow_def_of_ne_zero hz,
    ← exp_add, mul_comm (log z) a, log_exp_eq_sub_unwinding]
  congr 1
  ring

/-- `thm-power-unwinding`, the sufficient condition: if `-π < Im (a Log z) ≤ π`
then `(z^a)^b = z^(ab)`. -/
theorem cpow_cpow_of_im_mem {z : ℂ} (hz : z ≠ 0) (a b : ℂ)
    (h₁ : -π < (a * log z).im) (h₂ : (a * log z).im ≤ π) :
    (z ^ a) ^ b = z ^ (a * b) := by
  rw [cpow_cpow_eq_unwinding hz, (unwinding_eq_zero_iff _).mpr ⟨h₁, h₂⟩]
  simp

/-- `thm-power-unwinding`, the other sufficient condition: an integer outer
exponent. -/
theorem cpow_cpow_int {z : ℂ} (hz : z ≠ 0) (a : ℂ) (n : ℤ) :
    (z ^ a) ^ (n : ℂ) = z ^ (a * n) := by
  rw [cpow_cpow_eq_unwinding hz]
  have : exp (-(2 * π * I) * (n : ℂ) * (unwinding (a * log z) : ℂ)) = 1 := by
    rw [exp_eq_one_iff]
    exact ⟨-(n * unwinding (a * log z)), by push_cast; ring⟩
  rw [this, mul_one]

/-- `thm-power-unwinding`, the square root: for `z ≠ 0`, `√(z²) = z` exactly
when `-π/2 < Arg z ≤ π/2`. Here `√w` is the principal power `w ^ (1/2)`. -/
theorem sqrt_sq_eq_self_iff {z : ℂ} (hz : z ≠ 0) :
    (z ^ 2) ^ (1 / 2 : ℂ) = z ↔ -(π / 2) < arg z ∧ arg z ≤ π / 2 := by
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  have key : (z ^ 2) ^ (1 / 2 : ℂ) = exp (log (z * z) / 2) := by
    rw [cpow_def_of_ne_zero hz2, sq]
    congr 1
    ring
  rw [key]
  constructor
  · intro h
    by_contra hc
    have hc' : π < arg z + arg z ∨ arg z + arg z ≤ -π := by
      by_cases h1 : -(π / 2) < arg z
      · left
        have : π / 2 < arg z := by
          by_contra h3; exact hc ⟨h1, not_lt.mp h3⟩
        linarith
      · right; linarith [not_lt.mp h1]
    have hneg : exp (log z + π * I) = -z ∧ exp (log z - π * I) = -z := by
      constructor
      · rw [exp_add, exp_log hz, exp_pi_mul_I]; ring
      · rw [exp_sub, exp_log hz, exp_pi_mul_I]; field_simp
    rcases hc' with hc' | hc'
    · rw [(log_mul_eq_add_log_sub_two_pi_mul_I_iff).mpr hc'] at h
      have : (log z + log z - 2 * π * I) / 2 = log z - π * I := by ring
      rw [this, hneg.2] at h
      exact hz (by linear_combination -h / 2)
    · rw [(log_mul_eq_add_log_add_two_pi_mul_I_iff).mpr hc'] at h
      have : (log z + log z + 2 * π * I) / 2 = log z + π * I := by ring
      rw [this, hneg.1] at h
      exact hz (by linear_combination -h / 2)
  · rintro ⟨h1, h2⟩
    rw [(log_mul_eq_add_log_iff hz hz).mpr ⟨by linarith, by linarith⟩]
    have : (log z + log z) / 2 = log z := by ring
    rw [this, exp_log hz]

/-- `exm-cuts-chapter-one`: for real `x < 1`, the logarithm rule of chapter 1
fails by `2πi`: `Log ((x-1)(x-3)) = Log (x-1) + Log (x-3) - 2πi`. -/
theorem chapter_one_rule_fails {x : ℝ} (hx : x < 1) :
    log (((x - 1 : ℝ) : ℂ) * ((x - 3 : ℝ) : ℂ)) =
      log ((x - 1 : ℝ) : ℂ) + log ((x - 3 : ℝ) : ℂ) - 2 * π * I := by
  apply (log_mul_eq_add_log_sub_two_pi_mul_I_iff).mpr
  rw [arg_ofReal_of_neg (by linarith), arg_ofReal_of_neg (by linarith)]
  linarith [Real.pi_pos]

/-- `exm-cuts-chapter-one`: for real `1 < x < 3` the rule holds. -/
theorem chapter_one_rule_holds_between {x : ℝ} (h1 : 1 < x) (h3 : x < 3) :
    log (((x - 1 : ℝ) : ℂ) * ((x - 3 : ℝ) : ℂ)) =
      log ((x - 1 : ℝ) : ℂ) + log ((x - 3 : ℝ) : ℂ) := by
  have ha : ((x - 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x - 1 ≠ 0)
  have hb : ((x - 3 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x - 3 ≠ 0)
  apply (log_mul_eq_add_log_iff ha hb).mpr
  rw [arg_ofReal_of_nonneg (by linarith), arg_ofReal_of_neg (by linarith)]
  constructor <;> linarith [Real.pi_pos]

/-- `sec-cuts-conventions`: Mathlib's argument takes the cut's values from
above, `arg (-1) = π`, and lies in `(-π, π]`. -/
theorem arg_neg_one_eq_pi_and_mem (z : ℂ) :
    arg (-1) = π ∧ -π < arg z ∧ arg z ≤ π :=
  ⟨arg_neg_one, neg_pi_lt_arg z, arg_le_pi z⟩

end RealAlgebraBook.Ch13
