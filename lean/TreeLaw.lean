import TreeSizes

/-! A random depth given by the slopes of the square-root interpolant. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

def grad (t : ℕ) := 1 / (a t + a (t+1))
def tail (m : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => if t < m then grad t else 0

def law (m t : ℕ) := tail m t - tail m (t+1)

theorem grad_pos (t : ℕ) : 0 < grad t := one_div_pos.mpr (add_pos (a_pos _) (a_pos _))

theorem law_nn (m t : ℕ) : 0 ≤ law m t := by
  rw [law,sub_nonneg]
  cases t with
  | zero =>
    simp only [tail]
    split
    · unfold grad
      exact (div_le_one (add_pos (a_pos _) (a_pos _))).mpr (by linarith [a_ge 0,a_ge 1])
    · norm_num
  | succ t =>
    simp only [tail]
    split
    · rename_i h
      rw [if_pos (show t < m by omega)]
      exact one_div_le_one_div_of_le (add_pos (a_pos _) (a_pos _))
        (add_le_add (a_mono (Nat.le_succ _)) (a_mono (Nat.le_succ _)))
    · split
      · exact (grad_pos _).le
      · exact le_rfl

theorem expect (m : ℕ) (u : ℕ → ℝ) :
    (∑ t : Fin (m+1), law m t * u t) =
      u 0 + ∑ t ∈ range m, grad t * (u (t+1) - u t) := by
  rw [Fin.sum_univ_eq_sum_range (fun t => law m t * u t)]
  simp only [law,sub_mul,sum_sub_distrib]
  rw [sum_range_succ' (fun t => tail m t * u t),
    sum_range_succ (fun t => tail m (t+1) * u t)]
  have he : (∑ t ∈ range m, tail m (t+1) * (u (t+1) - u t)) =
      ∑ t ∈ range m, grad t * (u (t+1) - u t) := by
    refine sum_congr rfl fun t ht => ?_
    rw [tail,if_pos (mem_range.mp ht)]
  rw [← he, show tail m 0 = 1 by rfl, show tail m (m+1) = 0 by simp [tail]]
  simp only [mul_sub,sum_sub_distrib]
  ring

theorem law_sum (m : ℕ) : (∑ t : Fin (m+1), law m t) = 1 := by
  simpa using expect m (fun _ => 1)

theorem grad_inc (t : ℕ) :
    grad t * ((b (t+1):ℝ) - b t) = a (t+1) - a t := by
  rw [grad,← a_sq,← a_sq,one_div,inv_mul_eq_div,div_eq_iff (add_pos (a_pos _) (a_pos _)).ne']
  ring

def rate : ℝ := (√2 - 1)^2

theorem rate_pos : 0 < rate := by
  have h : 1 < √(2:ℝ) := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),sqrt_nonneg 2]
  unfold rate
  positivity

theorem grad_root (t : ℕ) : grad t * (a (t+1) - a t) = rate := by
  rw [grad,one_div,inv_mul_eq_div,div_eq_iff (add_pos (a_pos _) (a_pos _)).ne',a_step,rate]
  have hs : (√(2:ℝ)) ^ 2 = 2 := sq_sqrt (by norm_num)
  linear_combination a t * (1 - √2) * hs

theorem expected_gain (m : ℕ) :
    (∑ t : Fin (m+1), law m t * (a t - 1)) = m * rate := by
  rw [expect m (fun t => a t - 1)]
  simp [sub_sub_sub_cancel_right,grad_root]

end Tree
end Separation

#print axioms Separation.Tree.grad_pos
#print axioms Separation.Tree.law_nn
#print axioms Separation.Tree.expect
#print axioms Separation.Tree.law_sum
#print axioms Separation.Tree.grad_inc
#print axioms Separation.Tree.rate_pos
#print axioms Separation.Tree.grad_root
#print axioms Separation.Tree.expected_gain
