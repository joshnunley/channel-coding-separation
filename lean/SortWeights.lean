import PriorUpper

/-! An exchange establishes a suitable ordering of the padded message set. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {B : Type} [Fintype B]

theorem arrange (q c : B → ℝ) :
    ∃ σ : Equiv.Perm B, ∀ i j, c i < c j → q (σ j) ≤ q (σ i) := by
  let inst := Fintype.ofInjective (fun σ : Equiv.Perm B => (σ : B → B))
    (fun _ _ h => Equiv.ext (congrFun h))
  let loss (σ : Equiv.Perm B) := ∑ i, c i * q (σ i)
  obtain ⟨σ,_,hσ⟩ := exists_min_image univ loss univ_nonempty
  refine ⟨σ,?_⟩
  intro i j hij
  have hn : i ≠ j := fun he => (lt_irrefl _) (he ▸ hij : c j < c j)
  let τ := (Equiv.swap i j).trans σ
  let gap := q (σ j) - q (σ i)
  have he : loss τ - loss σ = c i * gap - c j * gap := by
    calc
      _ = ∑ k, ((if k = i then c i * gap else 0) - if k = j then c j * gap else 0) := by
        unfold loss
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        by_cases hk : k = i
        · subst k
          simp [τ,gap,hn,mul_sub]
        by_cases ht : k = j
        · subst k
          simp [τ,gap,hk,mul_sub]
        simp [τ,hk,ht,Equiv.swap_apply_of_ne_of_ne hk ht]
      _ = _ := by rw [sum_sub_distrib]; simp
  have hl := hσ τ (mem_univ _)
  by_contra! hh
  have hp : 0 < gap := sub_pos.mpr hh
  linarith [mul_lt_mul_of_pos_right hij hp]

variable {A : Type}

def padded (p : A → ℝ) (f : A ↪ B) (i : B) :=
  if h : ∃ a, f a = i then p (Classical.choose h) else 0

omit [Fintype B] in
theorem padded_eq (p : A → ℝ) (f : A ↪ B) (a : A) :
    padded p f (f a) = p a := by
  have h : ∃ b, f b = f a := ⟨a,rfl⟩
  rw [padded,dif_pos h,f.injective (Classical.choose_spec h)]

omit [Fintype B] in
theorem padded_nn (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (f : A ↪ B) (i : B) :
    0 ≤ padded p f i := by
  unfold padded
  split
  · exact hp _
  · exact le_rfl

end Prior
end Separation

#print axioms Separation.Prior.arrange
#print axioms Separation.Prior.padded_eq
#print axioms Separation.Prior.padded_nn
