import Ancestors

/-! The second channel puts extra mass on descendants of the selected node. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {m : ℕ}

def low (t : ℕ) := a t / (1 + a t)
def density (y : Node m) (z : Leaf m) := if below z y then a y.1 else low y.1
def back (m : ℕ) (y : Node m) (z : Leaf m) := density y z / b m

theorem low_pos (t : ℕ) : 0 < low t :=
  div_pos (a_pos _) (add_pos zero_lt_one (a_pos _))

theorem low_le (t : ℕ) : low t ≤ 1 := by
  rw [low,div_le_one (add_pos zero_lt_one (a_pos _))]
  linarith

theorem density_nn (y : Node m) (z : Leaf m) : 0 ≤ density y z := by
  unfold density
  split
  · exact (a_pos _).le
  · exact (low_pos _).le

theorem density_le (y : Node m) (z : Leaf m) : density y z ≤ a m := by
  unfold density
  split
  · exact a_mono (Nat.le_of_lt_succ y.1.isLt)
  · exact (low_le _).trans (a_ge _)

theorem cylinder (y : Node m) (v : ℝ) :
    (∑ z : Leaf m, if below z y then v else 0) = (b m : ℝ) / b y.1 * v := by
  have hh := prefix_sum (Nat.le_of_lt_succ y.1.isLt)
    (fun i => if i = y.2 then v else 0)
  simpa [below] using hh

theorem density_mass (y : Node m) : (∑ z, density y z) = b m := by
  have he (z : Leaf m) :
      density y z = low y.1 + if below z y then a y.1 - low y.1 else 0 := by
    unfold density
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib,cylinder,sum_const,card_univ,nsmul_eq_mul]
  change (Fintype.card (Fin (b m)) : ℝ) * _ + _ = _
  rw [Fintype.card_fin,low,← a_sq y.1]
  have hp := a_pos y.1
  field_simp
  ring

theorem valid_back (m : ℕ) : valid (back m) := by
  constructor
  · exact fun y z => div_nonneg (density_nn _ _) (b_real _).le
  intro y
  unfold back
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,density_mass,mul_inv_cancel₀ (b_real _).ne']

theorem excess (h : ℕ) (y : Node m) :
    (∑ z, max (density y z - offset h) 0) ≤ b m * grad h := by
  by_cases hh : offset h ≤ low y.1
  · have he (z : Leaf m) : max (density y z - offset h) 0 = density y z - offset h := by
      apply max_eq_left
      rw [sub_nonneg]
      unfold density
      split
      · exact hh.trans ((low_le _).trans (a_ge _))
      · exact hh
    simp_rw [he]
    rw [sum_sub_distrib,density_mass,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    nlinarith [mul_le_mul_of_nonneg_left (line_one h) (b_real m).le]
  have he (z : Leaf m) : max (density y z - offset h) 0 ≤
      if below z y then grad h * b y.1 else 0 := by
    unfold density
    split
    · exact max_le (by linarith [line_ge h y.1]) (mul_pos (grad_pos _) (b_real _)).le
    · exact max_le (sub_nonpos.mpr (le_of_not_ge hh)) le_rfl
  refine (sum_le_sum fun z _ => he z).trans ?_
  rw [cylinder]
  have hp := b_real y.1
  exact le_of_eq (by field_simp)

end Tree
end Separation

#print axioms Separation.Tree.low_pos
#print axioms Separation.Tree.low_le
#print axioms Separation.Tree.density_nn
#print axioms Separation.Tree.density_le
#print axioms Separation.Tree.cylinder
#print axioms Separation.Tree.density_mass
#print axioms Separation.Tree.valid_back
#print axioms Separation.Tree.excess
