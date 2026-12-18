import Bundles

/-! Order the labels by weight, in groups of size 1, M, ..., M^d. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

abbrev Group (M d : ℕ) := Σ i : Fin (d+1), Fin (M^i.val)

variable {M d : ℕ} {X Y : Type} [Fintype Y]

def here (i : Fin (d+1)) (a : Group M d) : Prop := a.1 = i
def mark (i : Fin (d+1)) (j : Fin (M^i.val)) : Group M d := ⟨i,j⟩
def locate (hM : 0 < M) (i : Fin (d+1)) (a : Group M d) : Fin (M^i.val) :=
  if he : a.1 = i then he ▸ a.2 else ⟨0,pow_pos hM _⟩

def Sorted (p : Group M d → ℝ) := ∀ i j, i.1 < j.1 → p j ≤ p i

theorem mark_id (hM : 0 < M) (i : Fin (d+1)) (j : Fin (M^i.val)) :
    locate hM i (mark i j) = j := by simp [locate,mark]

theorem locate_id (hM : 0 < M) (i : Fin (d+1)) (a : Group M d) (h : here i a) :
    mark i (locate hM i a) = a := by
  cases a with
  | mk t j =>
    change t = i at h
    subst t
    rw [show (⟨i,j⟩ : Group M d) = mark i j from rfl,mark_id]

def first (M d : ℕ) : Group M d := ⟨0,⟨0,by simp⟩⟩

theorem first_unique (a : Group M d) (h : here 0 a) : a = first M d := by
  cases a with
  | mk t j =>
    change t = 0 at h
    subst t
    have hj : j = (first M d).2 := Fin.ext (by
      have hh := j.isLt
      simp at hh
      simp [first,hh])
    rw [hj]
    rfl

theorem combined (W : X → Y → ℝ) (p : Group M d → ℝ) (e : Group M d → X) (g : Y → Group M d) :
    (∑ i : Fin (d+1), piece W p e g (here i)) = success W p e g := by
  unfold piece success
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_eq_single (g y).1]
  · exact if_pos rfl
  · exact fun t _ ht => if_neg (Ne.symm ht)
  · simp

theorem piece_nn (W : X → Y → ℝ) (hw : valid W) (p : Group M d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : Group M d → X) (g : Y → Group M d) (i : Fin (d+1)) :
    0 ≤ piece W p e g (here i) := by
  refine sum_nonneg fun y _ => ?_
  split
  · exact mul_nonneg (hp _) (hw.1 _ _)
  · exact le_rfl

theorem groups_card (M d : ℕ) : Fintype.card (Group M d) = ∑ i ∈ range (d+1), M^i := by
  simp only [Group,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range]

end Prior
end Separation

#print axioms Separation.Prior.mark_id
#print axioms Separation.Prior.locate_id
#print axioms Separation.Prior.first_unique
#print axioms Separation.Prior.combined
#print axioms Separation.Prior.piece_nn
#print axioms Separation.Prior.groups_card
