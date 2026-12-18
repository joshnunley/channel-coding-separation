import PriceCap

/-! A probability vector and two channels with equal uniform profiles and different optima. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

theorem cap_pos : 0 < s.cap := add_pos (div_pos s.r_pos (sub_pos.mpr s.above))
  (mul_pos (by positivity) (div_pos s.ratio_pos (sub_pos.mpr s.ratio_lt)))

theorem change_weights {X Y : Type} [Fintype Y] (W : X → Y → ℝ)
    (e : s.Letter → X) (d : Y → s.Letter) :
    success W s.prior e d = success W s.p e d / s.budget := by
  simp only [success,win,prior,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun y _ => mul_right_comm _ _ _

theorem paid_pos : 0 < success s.showLevel s.prior id s.rep := by
  rw [s.change_weights]
  refine div_pos ?_ s.budget_pos
  have hp := lt_of_lt_of_le (show (0:ℝ) < s.d + 1 by positivity) s.paid_all
  exact pos_of_mul_pos_right hp s.total_pos.le

theorem prior_lower :
    valid s.showLevel ∧ valid s.hideLevel ∧ same s.showLevel s.hideLevel ∧
    (∀ x, 0 < s.prior x) ∧ (∑ x, s.prior x) = 1 ∧ 0 < success s.showLevel s.prior id s.rep ∧
    ∀ (e : s.Letter → Cell s.L) (g : Atom s.L → s.Letter),
      (((s.d:ℝ)+1) / s.cap) * success s.hideLevel s.prior e g ≤
        success s.showLevel s.prior id s.rep := by
  refine ⟨s.show_valid,s.hide_valid,s.matching,s.prior_pos,s.prior_sum,s.paid_pos,?_⟩
  intro e g
  rw [s.change_weights,s.change_weights,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ s.budget_pos.le
  apply le_of_mul_le_mul_left _ s.total_pos
  rw [mul_left_comm]
  have hc := mul_le_mul_of_nonneg_left (s.cost e g)
    (div_nonneg (show (0:ℝ) ≤ s.d + 1 by positivity) s.cap_pos.le)
  rw [div_mul_cancel₀ _ s.cap_pos.ne'] at hc
  exact hc.trans s.paid_all

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.cap_pos
#print axioms Separation.Prior.Setup.change_weights
#print axioms Separation.Prior.Setup.paid_pos
#print axioms Separation.Prior.Setup.prior_lower
