import Replacement

/-! A uniform code on a group of messages controls its contribution on the source. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {A X Y U Z : Type} [Fintype Y] [Fintype Z] {M k l : ℕ}

theorem restrict_code (W : X → Y → ℝ) (hw : valid W) (p : A → ℝ)
    (E : A → X) (D : Y → A) (S : A → Prop)
    (tag : Fin k → A) (project : A → Fin k) (hs : ∀ i, S i → tag (project i) = i)
    {c : ℝ} (hc : ∀ i, S i → p i ≤ c) (hn : 0 ≤ c) :
    piece W p E D S ≤ c * code W (E ∘ tag) (project ∘ D) := by
  rw [code,mul_sum]
  refine sum_le_sum fun y _ => ?_
  simp only [Function.comp_apply]
  split
  · rename_i h
    rw [hs (D y) h]
    exact mul_le_mul_of_nonneg_right (hc _ h) (hw.1 _ _)
  exact mul_nonneg hn (hw.1 _ _)

theorem bundle (W : X → Y → ℝ) (hw : valid W) (V : U → Z → ℝ) (hv : valid V)
    (h : Dominates V W) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (e : A → X) (d : Y → A) {E : A → U} {D : Z → A} (ho : Opt V p E D)
    (B S : A → Prop) (back : Fin l → A) (loc : A → Fin l)
    (hb : ∀ i, B (back i)) (hi : ∀ i, loc (back i) = i)
    (tag : Fin k → A) (project : A → Fin k) (hs : ∀ i, S i → tag (project i) = i)
    {c : ℝ} (hc : ∀ i, S i → p i ≤ c) (hn : 0 ≤ c) (ht : ∀ i, c ≤ p (back i))
    (hk : 0 < k) (hm : k = M*l) :
    piece W p e d S ≤ success V p E D + ((M:ℝ)-1) * piece V p E D B := by
  subst k
  obtain ⟨f,g,hg⟩ := h _ hk (e ∘ tag) (project ∘ d)
  refine (restrict_code W hw p e d S tag project hs hc hn).trans
    ((mul_le_mul_of_nonneg_left hg hn).trans ?_)
  have hh := replacement V hv p hp ho B back loc hb hi ht
    (f ∘ finProdFinEquiv) (finProdFinEquiv.symm ∘ g)
  simpa only [code,Function.comp_apply,Equiv.apply_symm_apply] using hh

theorem single (W : X → Y → ℝ) (hw : valid W) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (E : A → X) (D : Y → A) (S : A → Prop) (i : A) (hi : ∀ j, S j → j = i) :
    piece W p E D S ≤ p i := by
  calc
    _ ≤ ∑ y, p i * W (E i) y := by
      refine sum_le_sum fun y _ => ?_
      split
      · rename_i h
        exact le_of_eq (by rw [win,hi _ h])
      exact mul_nonneg (hp _) (hw.1 _ _)
    _ = _ := by rw [← mul_sum,hw.2,mul_one]

end Prior
end Separation

#print axioms Separation.Prior.restrict_code
#print axioms Separation.Prior.bundle
#print axioms Separation.Prior.single
