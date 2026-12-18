import Envelope

/-! A lower bound on the logarithm. Each square root halves the error
    constant in a quadratic remainder estimate. -/

noncomputable section
open Real
namespace Separation

def slope (x : ℝ) := 2*(x-1)/(x+1)

theorem slope_double {x : ℝ} (hx : 1 ≤ x) : slope (x*x) ≤ 2*slope x := by
  have hp : 0 < x := by linarith
  unfold slope
  field_simp
  linarith [pow_nonneg (sub_nonneg.mpr hx) 3]

theorem slope_error (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    slope x - log x ≤ (x-1)^2 / ((n:ℝ)+1) := by
  induction n generalizing x with
  | zero =>
    have hp : 0 < x := by linarith
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [log_inv] at hh
    have hl : slope x ≤ x-1 := by
      rw [slope,div_le_iff₀ (by positivity)]
      linarith [sq_nonneg (x-1)]
    have hu : x-1+(x⁻¹-1) = (x-1)^2/x := by field_simp; ring
    have ht := div_le_self (sq_nonneg (x-1)) hx
    rw [Nat.cast_zero,zero_add,div_one]
    linarith
  | succ n ih =>
    have hu : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
    have he : √x * √x = x := mul_self_sqrt (by linarith)
    have hs := slope_double hu
    rw [he] at hs
    have hlog := log_mul (by linarith : √x ≠ 0) (by linarith : √x ≠ 0)
    rw [he] at hlog
    have hb : 2*(√x - 1) ≤ x-1 := by nlinarith [sq_nonneg (√x-1)]
    have hq := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(√x-1)) hb 2
    calc
      _ ≤ 2*((√x-1)^2/((n:ℝ)+1)) := by linarith [ih hu]
      _ ≤ _ := by
        rw [Nat.cast_succ]
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℝ) n)]

theorem log_slope {x : ℝ} (hx : 1 ≤ x) : slope x ≤ log x := by
  by_contra! h
  have hp := sub_pos.mpr h
  obtain ⟨n,hn⟩ := exists_nat_gt ((x-1)^2 / (slope x - log x))
  have hh := (div_lt_iff₀ hp).mp hn
  have hu := (le_div_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mp (slope_error n hx)
  linarith

end Separation

#print axioms Separation.slope_double
#print axioms Separation.slope_error
#print axioms Separation.log_slope
