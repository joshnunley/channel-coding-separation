import Benchmark

/-! The direct protocol collects the weighted square sum. Each block
    contributes at least 1 - 1/n. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}

theorem block_score (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (j : Idx n) :
    1-1/n ≤ ∑ x : Slot n j, ∑ y : Side n, (entry A ⟨j,x⟩ y)^2 := by
  have hh (x : Slot n j) := row_eval A j x (fun a => a^2) (by norm_num)
  simp_rw [hh]
  rw [← mul_sum]
  have hu := mul_le_mul_of_nonneg_left ((valid_flip ha j).2.2) (sq_nonneg (amount n j))
  refine le_trans ?_ hu
  apply le_of_eq
  have he : (amount n j)^2 * (Graph.scale (Slot n j))^2 = K n j := by
    rw [← mul_pow,amount_scale hn]
    rfl
  have hp := (K_pos (by linarith : 0 < n) j).ne'
  rw [mul_left_comm, he, div_mul_cancel₀ _ hp]

theorem direct (hn : 128 ≤ n) {A : Family n} (ha : Valid A) :
    (count n:ℝ) * (1-1/n) ≤ pair (channel A) (task A) := by
  unfold pair
  rw [Fintype.sum_sigma]
  have hh := sum_le_sum (s := univ) fun j _ => block_score hn ha j
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  refine hh.trans ?_
  refine sum_le_sum fun j _ => sum_le_sum fun x _ => ?_
  rw [Fintype.sum_option]
  simp only [task,channel,mul_zero,zero_add,sq]
  exact le_rfl

theorem direct_pos (hn : 128 ≤ n) {A : Family n} (ha : Valid A) :
    0 < pair (channel A) (task A) := by
  have hc : (0:ℝ) < count n := by exact_mod_cast count_pos hn
  exact (mul_pos hc (sub_pos.mpr (inverse_lt hn))).trans_le (direct hn ha)

def target (n : ℝ) := n/2 - 3 * log n - 8

theorem numerical (hn : 128 ≤ n) :
    target n * (n+5) ≤ (count n:ℝ) * (1-1/n) := by
  have hp : 0 < n := by linarith
  have hh : n * height n / 2 ≤ (count n:ℝ) := Nat.le_ceil _
  apply le_trans _ (mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (inverse_lt hn).le))
  rw [mul_sub,mul_one, ← mul_div_assoc, mul_one,show n * height n / 2 / n = height n/2
    by field_simp]
  unfold height target
  linarith [log_nonneg (by linarith : 1 ≤ n)]

theorem comparison (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (r : Scheme n) :
    target n * (credit (channel A) r * pair (clear r) (task A)) ≤ pair (channel A) (task A) := by
  by_cases h : 0 ≤ target n
  · exact (mul_le_mul_of_nonneg_left (separated hn ha r) h).trans
      ((numerical hn).trans (direct hn ha))
  · have hz : 0 ≤ pair (clear r) (task A) := by
      rw [clear_pair]
      exact sum_nonneg fun _ _ => task_nn hn _ _ _
    exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h)
      (mul_nonneg (credit_pos _ (channel_nn hn ha) r) hz)).trans (direct_pos hn ha).le

end Blocks
end Separation

#print axioms Separation.Blocks.block_score
#print axioms Separation.Blocks.direct
#print axioms Separation.Blocks.direct_pos
#print axioms Separation.Blocks.numerical
#print axioms Separation.Blocks.comparison
