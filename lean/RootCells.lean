import Cells

/-! A channel with one row for each cell of each equal partition up
to size N. Its exact uniform profile is the square root, capped at √N. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists

open Prior
variable {N k : ℕ}

def root (c : Cell N) := √(lengthAt c : ℝ)
def tail (c : Cell N) := root c / (1 + root c)
def hill (c : Cell N) (z : Atom N) := if covers c z then root c else 0
def weight (c : Cell N) (z : Atom N) := if covers c z then root c else tail c
def cells (N : ℕ) (c : Cell N) (z : Atom N) := weight c z / Nat.factorial N

theorem root_pos (c : Cell N) : 0 < root c := by
  unfold root lengthAt
  positivity

theorem root_sq (c : Cell N) : root c ^ 2 = lengthAt c := Real.sq_sqrt (by positivity)

theorem tail_le (c : Cell N) : tail c ≤ 1 := by
  have hp := root_pos c
  rw [tail,div_le_one (by linarith)]
  linarith

theorem tail_root (c : Cell N) : tail c ≤ root c := by
  have hp := root_pos c
  rw [tail,div_le_iff₀ (by linarith)]
  nlinarith

theorem weight_bounds (c : Cell N) (z : Atom N) :
    0 ≤ weight c z ∧ weight c z ≤ root c ∧ weight c z ≤ 1 + hill c z := by
  have hp := root_pos c
  unfold weight hill
  split
  · exact ⟨hp.le,le_rfl,by linarith⟩
  exact ⟨by unfold tail; positivity,tail_root c,by simpa using tail_le c⟩

theorem weight_sum (c : Cell N) :
    ∑ z, weight c z = (Nat.factorial N : ℝ) := by
  have h (z : Atom N) : weight c z =
      tail c + if covers c z then root c - tail c else 0 := by
    unfold weight
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,cell_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← root_sq]
  have hp := root_pos c
  unfold tail
  field_simp
  ring

theorem hill_energy (c : Cell N) :
    (∑ z, hill c z ^ 2) = (Nat.factorial N : ℝ) := by
  have h (z : Atom N) : hill c z ^ 2 = if covers c z then (lengthAt c:ℝ) else 0 := by
    unfold hill
    split <;> simp [root_sq]
  simp_rw [h]
  rw [cell_sum,div_mul_cancel₀ _ (by unfold lengthAt; positivity)]

theorem cells_valid (N : ℕ) : valid (cells N) := by
  constructor
  · exact fun c z => div_nonneg (weight_bounds c z).1 (atom_pos _).le
  intro c
  unfold cells
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,weight_sum,mul_inv_cancel₀ (atom_pos _).ne']

theorem above_tangent (c : Cell N) {u : ℝ} (hu : 0 < u) :
    (∑ z, max (weight c z - u/2) 0) ≤ (Nat.factorial N:ℝ) / (2*u) := by
  have hp := root_pos c
  have hn := atom_pos N
  by_cases hs : u/2 ≤ tail c
  · have h (z : Atom N) : u/2 ≤ weight c z := by
      unfold weight
      split
      · exact hs.trans (tail_root c)
      exact hs
    simp_rw [fun z => max_eq_left (sub_nonneg.mpr (h z))]
    rw [sum_sub_distrib,weight_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg hn.le (sq_nonneg (u-1))]
  have h (z : Atom N) : max (weight c z - u/2) 0 =
      if covers c z then max (root c - u/2) 0 else 0 := by
    unfold weight
    split
    · rfl
    exact max_eq_right (sub_nonpos.mpr (le_of_not_ge hs))
  simp_rw [h]
  rw [cell_sum,← root_sq]
  rcases le_total 0 (root c - u/2) with he|he
  · rw [max_eq_left he]
    field_simp
    nlinarith [sq_nonneg (root c - u)]
  rw [max_eq_right he,mul_zero]
  positivity

end Lists
end Separation

#print axioms Separation.Lists.cells_valid
#print axioms Separation.Lists.hill_energy
#print axioms Separation.Lists.above_tangent
