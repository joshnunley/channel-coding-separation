import Prediction

/-! From matrix estimates to ratios of the two independently optimized
prediction probabilities, including the cost of arbitrary observations. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

variable [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty Z]

omit [Nonempty A] [Nonempty Y] [Nonempty Z] in
theorem transfer {W : X → Y → ℝ} {V : U → Z → ℝ} {F : D → A → ℝ} {r : ℝ}
    (hv : valid V) (hf : law F) (hr : 0 ≤ r)
    (h : ∀ G : Y → X → ℝ, (∀ y x, 0 ≤ G y x) → ∃ e d, pair W G ≤ r * run V G e d) :
    best W F / best V F ≤ r := by
  obtain ⟨e,d,hp⟩ := (maximum W F).1
  obtain ⟨f,g,he⟩ := h _ (combine_nn hf.1 e d)
  rw [collect,hp,regroup] at he
  exact (div_le_iff₀ (best_pos hv hf)).mpr (he.trans
    (mul_le_mul_of_nonneg_left ((maximum V F).2 _ _) hr))

omit [Nonempty A] [Nonempty Z] in
theorem upper {W : X → Y → ℝ} {V : U → Z → ℝ} {F : D → A → ℝ}
    (hw : valid W) (hv : valid V) (hd : Dominates V W) (hf : law F) :
    best W F / best V F ≤ 2 + log (width X Y)/2 :=
  (transfer hv hf (factor_pos _) (fun G => order_upper W V G hw hv hd)).trans
    (logarithmic _ (width_pos _ _))

omit [Nonempty A] [Nonempty Z] in
theorem list_upper {N : ℕ} {V : U → Z → ℝ} {F : D → A → ℝ}
    (hn : 0 < N) (hv : valid V) (hd : Dominates V (Lists.report N)) (hf : law F) :
    best (Lists.report N) F / best V F ≤ (log N/2+2)/√π+1 := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have ht := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
  exact transfer hv hf (by positivity) (fun G => Lists.converse V G hn hv hd)

omit [Nonempty Z] in
theorem from_gap {W : X → Y → ℝ} {V : U → Z → ℝ} {r : ℝ}
    (hv : valid V) (h : GuessGap W V r) :
    ∃ F : Y → X → ℝ, law F ∧ r ≤ best W F / best V F := by
  obtain ⟨F,hf,hm,_,hg⟩ := h
  obtain ⟨e,d,he⟩ := (maximum V F).1
  refine ⟨F,⟨hf,hm⟩,(le_div_iff₀ (best_pos hv ⟨hf,hm⟩)).mpr ?_⟩
  rw [← he]
  exact (hg e d).trans ((maximum W F).2 id id)

end Prediction
end Separation

#print axioms Separation.Prediction.upper
#print axioms Separation.Prediction.list_upper
#print axioms Separation.Prediction.from_gap
