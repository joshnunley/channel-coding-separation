import SinglePrice

/-! The credited benchmark is a lower bound for the value of EVERY
channel that wins the uniform comparisons, even with different widths. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

variable [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty Z]

omit [Nonempty A] [Nonempty Z] in
theorem benchmark_order {W : X → Y → ℝ} {V : U → Z → ℝ} {F : D → A → ℝ}
    (hv : valid V) (hd : Dominates V W) (hf : ∀ d a, 0 ≤ F d a) :
    single W F ≤ best V F := by
  obtain ⟨r,hr⟩ := (chosen W F).1
  obtain ⟨e,d,he⟩ := (maximum (perfect r.n) F).1
  obtain ⟨p⟩ : Nonempty (Fin (r.n+1) ↪ X) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]; exact (lt_min_iff.mp r.small).1)
  obtain ⟨q⟩ : Nonempty (Fin (r.n+1) ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]; exact (lt_min_iff.mp r.small).2)
  let r' := reassign r (Function.invFun p) q
  let E := p ∘ e
  let D' := d ∘ Function.invFun q
  have h₁ : r'.send ∘ E = e := by
    funext a
    exact Function.leftInverse_invFun p.injective _
  have h₂ : D' ∘ r'.read = d := by
    funext i
    exact congrArg d (Function.leftInverse_invFun q.injective i)
  obtain ⟨a,b,h⟩ := simulate_code W V (combine F E D') hv (combine_nn hf E D') hd r'
  rw [via_labels,h₁,h₂,regroup] at h
  change credit W r * run (perfect r.n) F e d ≤ _ at h
  rw [he] at h
  rw [← hr]
  exact h.trans ((maximum _ _).2 _ _)

end Prediction
end Separation

#print axioms Separation.Prediction.benchmark_order
