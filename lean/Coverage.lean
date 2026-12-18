import Assembly

/-! Coverage of any list of columns, regardless of how the list was chosen. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}

def part (s : Finset (Side n)) (j : Idx n) : Finset (Slot n j) :=
  univ.filter fun y => (⟨j,y⟩ : Side n) ∈ s

def reward (A : Family n) (s : Finset (Side n)) (x : Side n) :=
  amount n x.1 * Graph.touches (part s x.1) (A x.1 x.2)

theorem split_card (s : Finset (Side n)) :
    (∑ j, ((part s j).card : ℝ)) = s.card := by
  have he : (∑ a : Side n, if a ∈ s then (1:ℝ) else 0) = s.card := by
    simp
  rw [Fintype.sum_sigma] at he
  simpa only [sum_boole,part] using he

theorem reward_pos (hn : 128 ≤ n) (A : Family n) (s : Finset (Side n)) (x : Side n) :
    0 ≤ reward A s x :=
  mul_nonneg (amount_pos hn _).le (Graph.touches_bound _ _).1

theorem chosen (hn : 128 ≤ n) (A : Family n) (s : Finset (Side n)) (x y : Side n)
    (hy : y ∈ s) : entry A x y ≤ reward A s x := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  by_cases hij : i = j
  · subst j
    rw [entry_same]
    split
    · rename_i hb
      have he : Graph.touches (part s i) (A i x) = 1 := by
        apply if_neg
        intro h
        have hh := h y (mem_filter.mpr ⟨mem_univ _,hy⟩)
        simp [hb] at hh
      simp [reward,he]
    · exact reward_pos hn _ _ _
  · have he : entry A ⟨i,x⟩ ⟨j,y⟩ = 0 := by simp [entry,hij]
    rw [he]
    exact reward_pos hn _ _ _

theorem amount_scale (hn : 128 ≤ n) (j : Idx n) :
    amount n j * Graph.scale (Slot n j) = point (start n) (1/n) j := by
  rw [amount, Graph.scale, Fintype.card_fin]
  exact div_mul_cancel₀ _ (by exact_mod_cast (size_pos (by linarith : 0 < n) j).ne')

theorem coverage (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (s : Finset (Side n)) :
    (∑ x, reward A s x) ≤ (1+1/n) *
      ∑ j : Idx n, point (start n) (1/n) j * Graph.hit (K n j) (part s j).card := by
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun j _ => ?_
  change (∑ x : Slot n j, amount n j * Graph.touches (part s j) (A j x)) ≤ _
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left ((ha j).1 (part s j)) (amount_pos hn j).le).trans ?_
  rw [← amount_scale hn j]
  exact le_of_eq (by ring)

end Blocks
end Separation

#print axioms Separation.Blocks.split_card
#print axioms Separation.Blocks.reward_pos
#print axioms Separation.Blocks.chosen
#print axioms Separation.Blocks.amount_scale
#print axioms Separation.Blocks.coverage
