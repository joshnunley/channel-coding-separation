import TwoWays

/-! The message weight is determined by the first resolution containing its index. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

theorem some_level (x : s.Letter) : ∃ i, x.val < s.K i := ⟨s.d,x.isLt⟩
def birth (x : s.Letter) := Nat.find (s.some_level x)
def p (x : s.Letter) := (s.r ^ s.birth x)⁻¹
def budget := ∑ x, s.p x
def prior (x : s.Letter) := s.p x / s.budget

theorem at_birth (x : s.Letter) : x.val < s.K (s.birth x) := Nat.find_spec (s.some_level _)
theorem born {x : s.Letter} {i : ℕ} (h : x.val < s.K i) : s.birth x ≤ i :=
  Nat.find_min' (s.some_level _) h

theorem p_pos (x : s.Letter) : 0 < s.p x := inv_pos.mpr (pow_pos s.r_pos _)

theorem p_le {x : s.Letter} {i : ℕ} (h : x.val < s.K i) :
    (s.r ^ i)⁻¹ ≤ s.p x :=
  (inv_le_inv₀ (pow_pos s.r_pos _) (pow_pos s.r_pos _)).mpr
    (pow_le_pow_right₀ s.above.le (s.born h))

theorem budget_pos : 0 < s.budget :=
  sum_pos (fun _ _ => s.p_pos _) ⟨⟨0,s.L_pos⟩,mem_univ _⟩

theorem prior_pos (x : s.Letter) : 0 < s.prior x := div_pos (s.p_pos _) s.budget_pos

theorem prior_sum : (∑ x, s.prior x) = 1 := by
  simp only [prior,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ s.budget_pos.ne'

def rep (y : s.Reply) : s.Letter := ⟨y.2.val,y.2.isLt.trans_le (s.K_le y.1)⟩

theorem hit (y : s.Reply) : s.showLevel (s.rep y) y = s.law y.1 :=
  if_pos (Fin.ext (Nat.mod_eq_of_lt y.2.isLt))

theorem paid (i : s.Level) :
    1 ≤ s.total * ∑ j : Fin (s.K i), win s.showLevel s.p id s.rep ⟨i,j⟩ := by
  rw [mul_sum]
  calc
    _ = ∑ _ : Fin (s.K i), (s.r ^ i.val)⁻¹ * s.weight i := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_left_comm, mul_comm (s.K i : ℝ),s.mass]
      exact (inv_mul_cancel₀ (pow_pos s.r_pos _).ne').symm
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      rw [win,id_eq,hit]
      change _ ≤ s.total * (s.p (s.rep ⟨i,j⟩) * (s.weight i / s.total))
      rw [mul_left_comm,mul_div_cancel₀ _ s.total_pos.ne']
      exact mul_le_mul_of_nonneg_right (s.p_le (x := s.rep ⟨i,j⟩) j.isLt) (s.weight_pos i).le

theorem paid_all :
    (s.d:ℝ)+1 ≤ s.total * success s.showLevel s.p id s.rep := by
  have he := sum_le_sum (s := univ) (fun i _ => s.paid i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_succ,← mul_sum] at he
  rw [success,Fintype.sum_sigma]
  exact he

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.some_level
#print axioms Separation.Prior.Setup.at_birth
#print axioms Separation.Prior.Setup.born
#print axioms Separation.Prior.Setup.p_pos
#print axioms Separation.Prior.Setup.p_le
#print axioms Separation.Prior.Setup.budget_pos
#print axioms Separation.Prior.Setup.prior_pos
#print axioms Separation.Prior.Setup.prior_sum
#print axioms Separation.Prior.Setup.hit
#print axioms Separation.Prior.Setup.paid
#print axioms Separation.Prior.Setup.paid_all
