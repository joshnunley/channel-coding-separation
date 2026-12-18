import Prefix
import LogSlope
import Mathlib.Tactic.LinearCombination

/-! An explicit logarithmic upper bound for the finite factor. -/

noncomputable section
open Finset Real
namespace Separation

theorem log_sqrt_twice {x : ℝ} (hx : 0 < x) : log x = 2 * log (√x) := by
  have hs := (sqrt_pos_of_pos hx).ne'
  have hh := log_mul hs hs
  rw [mul_self_sqrt hx.le] at hh
  linarith

theorem increment_log (i : ℕ) (hi : 0 < i) :
    4 * (increment i)^2 ≤ log ((i:ℝ)+1) - log (i:ℝ) := by
  have hp : 0 < (i:ℝ) := by positivity
  have hq : 0 < (i:ℝ)+1 := by positivity
  let x := √(i:ℝ)
  let y := √((i:ℝ)+1)
  have hx : 0 < x := sqrt_pos_of_pos hp
  have hy : 0 < y := sqrt_pos_of_pos hq
  have hxy : x ≤ y := sqrt_le_sqrt (by linarith)
  have he : (y+x)*(y-x) = 1 := by
    unfold y x
    rw [← sq_sub_sq,sq_sqrt hq.le,sq_sqrt hp.le]
    ring
  have hs := log_slope ((one_le_div hx).mpr hxy)
  have ha : slope (y/x) = 2*(y-x)^2 := by
    calc
      _ = 2*(y-x)/(y+x) := by unfold slope; field_simp
      _ = _ := by
        apply (div_eq_iff (by positivity)).mpr
        linear_combination -2*(y-x)*he
  rw [ha,log_div hy.ne' hx.ne'] at hs
  rw [log_sqrt_twice hq,log_sqrt_twice hp]
  change 4*(y-x)^2 ≤ 2*log y - 2*log x
  linarith

theorem logarithmic (n : ℕ) (hn : 0 < n) : factor n ≤ 2 + log n / 2 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [factor,increment]
  | succ n hn ih =>
    unfold factor at ih ⊢
    rw [sum_range_succ,Nat.cast_succ]
    linarith [increment_log n hn]

end Separation

#print axioms Separation.log_sqrt_twice
#print axioms Separation.increment_log
#print axioms Separation.logarithmic
