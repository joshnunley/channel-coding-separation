import Sizes

/-! A telescoping estimate for the sum of block sizes. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}

theorem size_step (hn : 128 ≤ n) (j : ℕ) :
    (size n j : ℝ) ≤ 202*n^6 * (exp ((↑(j+1 : ℕ):ℝ) * (2/n)) - exp ((j:ℝ)*(2/n))) := by
  have hp : 0 < n := by linarith
  apply (size_hi hn j).trans
  rw [K_eq hp, Nat.cast_succ, add_mul, one_mul,exp_add,← mul_sub_one]
  have hh : 2/n ≤ exp (2/n) - 1 := by linarith [add_one_le_exp (2/n)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh (exp_pos _).le) (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem count_hi (hn : 128 ≤ n) : (count n:ℝ) * (2/n) ≤ n - 6*log n - 9 := by
  have hp : 0 < n := by linarith
  have hh := height_pos hn
  have hu : (count n:ℝ) < n * height n / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  unfold height at hu
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hp).mpr
  linarith

theorem width_bound (hn : 128 ≤ n) :
    (∑ j : Fin (count n), (size n j : ℝ)) ≤ exp n := by
  have hp : 0 < n := by linarith
  rw [Fin.sum_univ_eq_sum_range (fun j => (size n j : ℝ))]
  apply (sum_le_sum (fun j _ => size_step hn j)).trans
  rw [← mul_sum,sum_range_sub (fun j => exp ((j:ℝ)*(2/n)))]
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (exp_pos _).le)
    (by positivity : (0:ℝ) ≤ 202*n^6))
  have hlog : log 202 ≤ 9 := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 202) (by norm_num : (202:ℝ) ≤ 2^8)
    rw [log_pow] at ht
    norm_num at ht
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (exp_pos _).ne',
    log_mul (by norm_num) (by positivity),log_pow,log_exp]
  norm_num
  linarith [count_hi hn]

theorem each_size (hn : 128 ≤ n) (j : Fin (count n)) : (size n j : ℝ) ≤ exp n :=
  (single_le_sum (f := fun i : Fin (count n) => (size n i : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (mem_univ j)).trans (width_bound hn)

end Blocks
end Separation

#print axioms Separation.Blocks.size_step
#print axioms Separation.Blocks.count_hi
#print axioms Separation.Blocks.width_bound
#print axioms Separation.Blocks.each_size
