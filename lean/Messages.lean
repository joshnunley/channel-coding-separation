import SortWeights

/-! The finite upper comparison for any message weights on any eligible finite set. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {A B X Y U Z : Type} [Nonempty A] [Fintype Y] [Fintype Z]

theorem push (p : A → ℝ) (f : A ↪ B) (σ : Equiv.Perm B)
    (W : X → Y → ℝ) (e : A → X) (g : Y → A) :
    ∃ e' g', success W p e g = success W (padded p f ∘ σ) e' g' := by
  refine ⟨fun i => e (Function.invFun f (σ i)), fun y => σ.symm (f (g y)),?_⟩
  simp only [success,win,Function.comp_apply,Equiv.apply_symm_apply,padded_eq,
    Function.leftInverse_invFun f.injective _]

theorem pull (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (f : A ↪ B) (σ : Equiv.Perm B)
    (V : U → Z → ℝ) (hv : valid V) (E : B → U) (D : Z → B) :
    ∃ e g, success V (padded p f ∘ σ) E D ≤ success V p e g := by
  refine ⟨fun a => E (σ.symm (f a)),fun z => Function.invFun f (σ (D z)),?_⟩
  refine sum_le_sum fun z _ => ?_
  by_cases h : ∃ a, f a = σ (D z)
  · obtain ⟨a,ha⟩ := h
    simp only [win,Function.comp_apply,← ha,padded_eq,Function.leftInverse_invFun f.injective _]
    rw [ha,Equiv.symm_apply_apply]
  · simp only [win,Function.comp_apply,padded,dif_neg h,zero_mul]
    exact mul_nonneg (hp _) (hv.1 _ _)

theorem messages [Fintype A] [Fintype U] [Nonempty U] {M d : ℕ} (hM : 0 < M)
    (size : Fintype.card A ≤ ∑ i ∈ range (d+1), M^i)
    (W : X → Y → ℝ) (hw : valid W) (V : U → Z → ℝ) (hv : valid V) (h : Dominates V W)
    (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (e : A → X) (g : Y → A) :
    ∃ E D, success W p e g ≤ ((d:ℝ) + M) * success V p E D := by
  rw [← groups_card] at size
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  obtain ⟨σ,hσ⟩ := arrange (padded p f) (fun i => (i.1.val : ℝ))
  have hs : Sorted (padded p f ∘ σ) :=
    fun i j hij => hσ i j (Nat.cast_lt.mpr hij)
  obtain ⟨e',g',he⟩ := push p f σ W e g
  obtain ⟨E,D,hd⟩ := prior_upper W V (padded p f ∘ σ) hM hw hv h
    (fun a => padded_nn p hp f (σ a)) hs e' g'
  obtain ⟨u,v,hh⟩ := pull p hp f σ V hv E D
  exact ⟨u,v,he.le.trans (hd.trans (mul_le_mul_of_nonneg_left hh (by positivity)))⟩

end Prior
end Separation

#print axioms Separation.Prior.push
#print axioms Separation.Prior.pull
#print axioms Separation.Prior.messages
