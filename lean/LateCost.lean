import GeometricCost

/-! Bound the contribution of levels finer than the requested message. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

variable (e : s.Letter → Cell s.L) (g : Atom s.L → s.Letter)

def term (z : Atom s.L) (i : s.Level) :=
  s.p (g z) * s.weight i * plateau s.L (s.K i) (e (g z)) z

theorem term_nn (z : Atom s.L) (i : s.Level) : 0 ≤ s.term e g z i :=
  mul_nonneg (mul_pos (s.p_pos _) (s.weight_pos _)).le
    ((valid_plateau _ (s.K_pos _)).1 _ _)

def fine (x : s.Letter) (z : Atom s.L) (i : s.Level) :=
  if s.birth x < i.val then s.p x * s.weight i * plateau s.L (s.K i) (e x) z else 0

theorem fine_nn (x : s.Letter) (z : Atom s.L) (i : s.Level) : 0 ≤ s.fine e x z i := by
  unfold fine
  split
  · exact mul_nonneg (mul_pos (s.p_pos _) (s.weight_pos _)).le
      ((valid_plateau _ (s.K_pos _)).1 _ _)
  · exact le_rfl

theorem fine_sum (x : s.Letter) :
    (∑ z, ∑ i, s.fine e x z i) ≤ s.p x * s.weight (s.birth x) * (s.ratio / (1-s.ratio)) := by
  rw [sum_comm,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (s.later x) (s.p_pos x).le)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  unfold fine
  by_cases hh : s.birth x < i.val
  · simp only [if_pos hh,← mul_sum,(valid_plateau _ (s.K_pos _)).2,mul_one]
  · simp [hh]

theorem all_fine :
    (∑ z, ∑ i, s.fine e (g z) z i) ≤ ((s.d:ℝ)+1) * (s.ratio / (1-s.ratio)) := by
  calc
    _ ≤ ∑ z, ∑ x, ∑ i, s.fine e x z i := by
      refine sum_le_sum fun z _ => ?_
      exact single_le_sum (f := fun x => ∑ i, s.fine e x z i)
        (fun x _ => sum_nonneg fun i _ => s.fine_nn e _ _ i) (mem_univ _)
    _ ≤ ∑ x, s.p x * s.weight (s.birth x) * (s.ratio / (1-s.ratio)) := by
      rw [sum_comm]
      exact sum_le_sum fun x _ => s.fine_sum e x
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right s.groups
        (div_pos s.ratio_pos (sub_pos.mpr s.ratio_lt)).le

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.term_nn
#print axioms Separation.Prior.Setup.fine_nn
#print axioms Separation.Prior.Setup.fine_sum
#print axioms Separation.Prior.Setup.all_fine
