import LateCost

/-! Combine the cost on coarse levels with the bound on fine levels. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

def cap := s.r / (s.r-1) + ((s.d:ℝ)+1) * (s.ratio / (1-s.ratio))

variable (e : s.Letter → Cell s.L) (g : Atom s.L → s.Letter)

theorem coarse_fine (z : Atom s.L) (i : s.Level) :
    s.term e g z i ≤
      ((if i.val ≤ s.birth (g z) then s.weight i * s.K i else 0) * s.p (g z)) /
        Nat.factorial s.L + s.fine e (g z) z i := by
  rcases le_or_gt i.val (s.birth (g z)) with h|h
  · rw [fine,if_neg (not_lt.mpr h),if_pos h,add_zero,term,plateau,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (atom_pos s.L).le
    rw [mul_comm _ (s.p _),← mul_assoc]
    exact mul_le_mul_of_nonneg_left (height_bounds (s.K_pos i) _ _).2
      (mul_pos (s.p_pos _) (s.weight_pos _)).le
  rw [fine,if_pos h,if_neg (not_le.mpr h),zero_mul,zero_div,zero_add]
  exact le_rfl

theorem atom_upper (z : Atom s.L) :
    (∑ i, s.term e g z i) ≤ s.r / (s.r-1) / Nat.factorial s.L +
      ∑ i, s.fine e (g z) z i := by
  refine le_trans (sum_le_sum (fun i _ => s.coarse_fine e g z i)) ?_
  rw [sum_add_distrib]
  apply add_le_add _ le_rfl
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right (s.earlier (g z)) (inv_pos.mpr (atom_pos _)).le

theorem cost :
    s.total * success s.hideLevel s.p e g ≤ s.cap := by
  have he : s.total * success s.hideLevel s.p e g = ∑ z, ∑ i, s.term e g z i := by
    unfold success win term hideLevel
    simp only [mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
    rw [law]
    have hp := s.total_pos
    field_simp
  rw [he,cap]
  refine le_trans (sum_le_sum fun z _ => s.atom_upper e g z) ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ (atom_pos s.L).ne']
  exact add_le_add le_rfl (s.all_fine e g)

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.coarse_fine
#print axioms Separation.Prior.Setup.atom_upper
#print axioms Separation.Prior.Setup.cost
