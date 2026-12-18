import Coincide

/-! A binary guessing task separates the channels despite identical uniform codes. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {m : ℕ}

def bump (y : Node m) (z : Leaf m) := if below z y then a y.1 else 0

theorem bump_sum (y : Node m) : (∑ z, bump y z ^ 2) = b m := by
  have he (z : Leaf m) : bump y z ^ 2 =
      if below z y then (b y.1 : ℝ) else 0 := by
    unfold bump
    split
    · exact a_sq _
    · norm_num
  simp_rw [he]
  rw [cylinder,div_mul_cancel₀ _ (b_real _).ne']

theorem test_budget (y : Node m) :
    (∑ x, ((test m y x)^2 + 2 * test m y x)) ≤ (b m : ℝ) := by
  rw [← bump_sum y]
  apply sum_le_sum
  intro x _
  unfold bump test
  split <;> linarith

theorem compare_entry (x z : Leaf m) (u y : Node m) :
    2 * (density u z * test m y x) ≤
      bump u z ^ 2 + ((test m y x)^2 + 2 * test m y x) := by
  have hd : density u z ≤ 1 + bump u z := by
    unfold density bump
    split
    · linarith
    · linarith [low_le u.1]
  nlinarith [mul_le_mul_of_nonneg_right hd (test_nn m y x),
    sq_nonneg (bump u z - test m y x)]

theorem every_code (e : Leaf m → Node m) (d : Leaf m → Node m) :
    run (back m) (test m) e d ≤ b m := by
  have hs := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun z _ => compare_entry x z (e x) (d z)))
  simp only [sum_add_distrib,← mul_sum,bump_sum] at hs
  have ht : (∑ x, ∑ z, ((test m (d z) x)^2 + 2 * test m (d z) x)) ≤
      (b m:ℝ) * b m := by
    rw [sum_comm]
    simpa [Leaf] using sum_le_sum (s := univ) (fun z _ => test_budget (d z))
  simp only [sum_add_distrib,← mul_sum] at ht
  have he : (b m:ℝ) * run (back m) (test m) e d =
      ∑ x, ∑ z, density (e x) z * test m (d z) x := by
    unfold run back
    simp_rw [mul_sum,← mul_assoc,mul_div_cancel₀ _ (b_real m).ne']
  rw [← he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at hs
  apply le_of_mul_le_mul_left _ (b_real m)
  linarith

end Tree
end Separation

#print axioms Separation.Tree.bump_sum
#print axioms Separation.Tree.test_budget
#print axioms Separation.Tree.compare_entry
#print axioms Separation.Tree.every_code
