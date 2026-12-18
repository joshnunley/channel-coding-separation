import Prefix

/-! Combining the two decreasing lists of greedy gains. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]
open Real

variable [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) (F : Y → X → ℝ)

omit [Nonempty Y] in
theorem gain_sum (n : ℕ) : ∑ i ∈ range n, gain W i = score W n := by
  induction n with
  | zero => simp [score,cover]
  | succ n ih => rw [sum_range_succ,ih,score_step]

def geometric (n : ℕ) := √(gain W n * gain F n)

theorem geometric_mono (n : ℕ) : geometric W F (n+1) ≤ geometric W F n :=
  sqrt_le_sqrt (mul_le_mul (decreasing W _) (decreasing F _) (gain_pos F _) (gain_pos W _))

theorem geometric_sum (n : ℕ) :
    ∑ i ∈ range n, geometric W F i ≤ √(score W n * score F n) := by
  have hh := sum_sqrt_mul_sqrt_le (range n) (gain_pos W) (gain_pos F)
  rw [← sqrt_mul (sum_nonneg (fun i _ => gain_pos W i)), gain_sum, gain_sum] at hh
  simpa only [geometric,sqrt_mul (gain_pos W _)] using hh

theorem sharp (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ i < width X Y, score W (i+1) / ((i:ℝ)+1) * score F (i+1) ≤ M) :
    pair W F ≤ factor (width X Y) * M := by
  apply (residual_bound W F hw hf).trans
  have hh := weighted (c := geometric W F) (n := width X Y) hM
    (fun _ => sqrt_nonneg _) (geometric_mono W F) (by
      intro j hj
      apply (geometric_sum W F j).trans
      apply sqrt_le_sqrt
      cases j with
      | zero => simp [score,cover]
      | succ i =>
        have ht := bound i hj
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at ht
        rw [Nat.cast_succ,mul_comm ((i:ℝ)+1)]
        exact ht)
  simpa only [geometric, sq_sqrt (mul_nonneg (gain_pos W _) (gain_pos F _))] using hh

end Separation

#print axioms Separation.gain_sum
#print axioms Separation.geometric_mono
#print axioms Separation.geometric_sum
#print axioms Separation.sharp
