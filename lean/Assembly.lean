import Parameters
import Link

/-! Place the graphs on disjoint blocks. The value on each edge in a
    particular block is constant, and the transpose just swaps the sides. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

abbrev Idx (n : ℝ) := Fin (count n)
abbrev Slot (n : ℝ) (j : Idx n) := Fin (size n j)
abbrev Side (n : ℝ) := Σ j : Idx n, Slot n j
abbrev Family (n : ℝ) := ∀ j : Idx n, Graph.Grid (Slot n j)

variable {n : ℝ}

def Valid (A : Family n) := ∀ j : Idx n, Graph.Good (K n j) (1/n) (A j)
def flip (A : Family n) : Family n := fun j => Graph.tr (A j)

theorem valid_flip {A : Family n} (ha : Valid A) : Valid (flip A) := by
  intro j
  refine ⟨(ha j).2.1,(ha j).1,?_⟩
  have he : Graph.edges (flip A j) = Graph.edges (A j) := by
    simp only [Graph.edges,Graph.degree,Graph.touches_single,flip,Graph.tr]
    rw [sum_comm]
    rfl
  rw [he]
  exact (ha j).2.2

theorem valid_family (hn : 128 ≤ n) : ∃ A : Family n, Valid A := by
  choose A ha using good_block hn
  exact ⟨A,ha⟩

theorem inhabited (hn : 128 ≤ n) : Nonempty (Side n) := by
  let j : Idx n := ⟨0,count_pos hn⟩
  exact ⟨⟨j,⟨0,size_pos (by linarith) _⟩⟩⟩

theorem total (hn : 128 ≤ n) : (Fintype.card (Side n) : ℝ) ≤ exp n := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  simpa only [Fintype.card_fin] using width_bound hn

def amount (n : ℝ) (j : Idx n) := point (start n) (1/n) j / size n j

theorem amount_pos (hn : 128 ≤ n) (j : Idx n) : 0 < amount n j := by
  have hp := size_pos (by linarith : 0 < n) j
  unfold amount point
  positivity

def entry (A : Family n) (x y : Side n) :=
  if h : x.1 = y.1 then
    if A x.1 x.2 (h.symm ▸ y.2) then amount n x.1 else 0
  else 0

theorem entry_same (A : Family n) (j : Idx n) (x y : Slot n j) :
    entry A ⟨j,x⟩ ⟨j,y⟩ = if A j x y then amount n j else 0 := by simp [entry]

theorem entry_swap (A : Family n) (x y : Side n) : entry (flip A) y x = entry A x y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases he : i = j
  · subst j
    rw [entry_same,entry_same]
    rfl
  · simp [entry,he,Ne.symm he]

theorem entry_pos (hn : 128 ≤ n) (A : Family n) (x y : Side n) : 0 ≤ entry A x y := by
  unfold entry
  split
  · split
    · exact (amount_pos hn _).le
    · exact le_rfl
  · exact le_rfl

theorem row_eval (A : Family n) (j : Idx n) (x : Slot n j) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ y, f (entry A ⟨j,x⟩ y)) =
      f (amount n j) * Graph.degree {x} (Graph.tr (A j)) := by
  rw [Fintype.sum_sigma,sum_eq_single j]
  · rw [Graph.degree,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [entry_same,Graph.touches_single,Graph.tr]
    cases A j x y <;> simp [hf]
  · intro i _ hi
    simp [entry,Ne.symm hi,hf]
  · simp

end Blocks
end Separation

#print axioms Separation.Blocks.valid_flip
#print axioms Separation.Blocks.valid_family
#print axioms Separation.Blocks.inhabited
#print axioms Separation.Blocks.total
#print axioms Separation.Blocks.amount_pos
#print axioms Separation.Blocks.entry_same
#print axioms Separation.Blocks.entry_swap
#print axioms Separation.Blocks.entry_pos
#print axioms Separation.Blocks.row_eval
