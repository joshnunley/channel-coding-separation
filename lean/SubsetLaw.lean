import RootProfile

/-! The tensor product of N two-point laws. Missing a whole codebook
has a product formula, as does containing every prescribed letter. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists

variable {N : ℕ}
abbrev Book (N : ℕ) := Finset (Fin N)

def prob (p : ℝ) (s : Book N) := p ^ s.card * (1-p) ^ (N - s.card)
def hit (a s : Book N) := ¬ Disjoint s a

theorem prob_nn {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (s : Book N) :
    0 ≤ prob p s := by
  unfold prob
  have := sub_nonneg.mpr hp'
  positivity

theorem expand (p : ℝ) (a b : Fin N → Prop) [DecidablePred a] [DecidablePred b] :
    (∑ s : Book N, if (∀ i ∈ s, a i) ∧ (∀ i ∈ univ \ s, b i) then prob p s else 0) =
      ∏ i, ((if a i then p else 0) + if b i then 1-p else 0) := by
  rw [prod_add,powerset_univ]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_ite_zero,prod_ite_zero,prod_const,prod_const,card_sdiff_of_subset (subset_univ s),
    card_univ,Fintype.card_fin]
  unfold prob
  split_ifs <;> simp_all

theorem total (N : ℕ) (p : ℝ) : ∑ s : Book N, prob p s = 1 := by
  simpa using expand (N := N) p (fun _ => True) (fun _ => True)

theorem miss (p : ℝ) (a : Book N) :
    (∑ s : Book N, if Disjoint s a then prob p s else 0) = (1-p)^a.card := by
  have hx := expand p (fun i => i ∉ a) (fun _ => True)
  have he (i : Fin N) :
      ((if i ∉ a then p else 0) + (if True then 1-p else 0)) = if i ∈ a then 1-p else 1 := by
    by_cases h : i ∈ a <;> simp [h]
  simp only [and_true,implies_true] at hx
  have hq := hx.trans (prod_congr rfl fun i _ => he i)
  rw [prod_ite_mem,univ_inter,prod_const] at hq
  rw [← hq]
  refine sum_congr rfl fun s _ => ?_
  exact if_congr disjoint_left rfl rfl

theorem any_present (p : ℝ) (a : Book N) :
    (∑ s : Book N, if hit a s then prob p s else 0) = 1-(1-p)^a.card := by
  rw [← miss p a,← total N p,← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : Disjoint s a <;> simp [hit,h]

theorem all_present (p : ℝ) (a : Book N) :
    (∑ s : Book N, if a ⊆ s then prob p s else 0) = p^a.card := by
  have hx := expand p (fun _ => True) (fun i => i ∉ a)
  have he (i : Fin N) :
      ((if True then p else 0) + (if i ∉ a then 1-p else 0)) = if i ∈ a then p else 1 := by
    by_cases h : i ∈ a <;> simp [h]
  simp only [true_and,implies_true] at hx
  have hq := hx.trans (prod_congr rfl fun i _ => he i)
  rw [prod_ite_mem,univ_inter,prod_const] at hq
  rw [← hq]
  refine sum_congr rfl fun s _ => ?_
  apply if_congr _ rfl rfl
  constructor
  · intro h i hi ha
    exact (mem_sdiff.mp hi).2 (h ha)
  · intro h i hi
    by_contra hn
    exact h _ (mem_sdiff.mpr ⟨mem_univ _,hn⟩) hi

theorem hits_iff (a s : Book N) : hit a s ↔ ∃ i ∈ a, i ∈ s := by
  simp [hit,Finset.not_disjoint_iff, and_comm]

theorem one (p : ℝ) (i : Fin N) :
    (∑ s : Book N, if i ∈ s then prob p s else 0) = p := by
  simpa using all_present p {i}

theorem two (p : ℝ) (i j : Fin N) :
    (∑ s : Book N, if i ∈ s ∧ j ∈ s then prob p s else 0) =
    if i = j then p else p^2 := by
  by_cases h : i = j
  · subst j; simpa using one p i
  simpa [h,Finset.insert_subset_iff] using all_present p {i,j}

end Lists
end Separation

#print axioms Separation.Lists.any_present
#print axioms Separation.Lists.all_present
