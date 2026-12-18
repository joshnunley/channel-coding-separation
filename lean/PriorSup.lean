import PriorLimit
import PredictionSup

/-! A single operational optimum for exact delivery uses a diagonal
joint law. The size budget applies to messages, irrespective of the
possibly much larger input and output alphabets. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]


def priors (eq : Bool) (N : ℕ) : Set ℝ :=
  {r | ∃ (A X Y U Z : Type) (_ : Fintype A) (_ : Fintype X) (_ : Fintype Y)
      (_ : Fintype U) (_ : Fintype Z),
    Nonempty A ∧ Nonempty X ∧ Nonempty Y ∧ Nonempty U ∧ Nonempty Z ∧ Fintype.card A ≤ N ∧
    ∃ (W : X → Y → ℝ) (V : U → Z → ℝ) (p : A → ℝ),
      valid W ∧ valid V ∧ condition eq W V ∧ (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
      best W (exactTask p) / best V (exactTask p) = r}

def priorMax (eq : Bool) (N : ℕ) := sSup (priors eq N)

variable {N : ℕ} {a b : ℝ}

theorem prior_cap (eq : Bool) (h : Prior.Upper N b) (hb : 0 ≤ b) :
    ∀ r ∈ priors eq N, r ≤ b := by
  rintro _ ⟨A,X,Y,U,Z,_,_,_,_,_,_,_,_,_,_,hn,W,V,p,hw,hv,hd,hp,hm,rfl⟩
  obtain ⟨e,d,he⟩ := (maximum W (exactTask p)).1
  obtain ⟨f,g,hf⟩ := h hn W V hw hv hd.1 p hp e d
  apply (div_le_iff₀ (best_pos hv (exact_law hp hm))).mpr
  rw [← exact_score,← exact_score,he] at hf
  exact hf.trans (mul_le_mul_of_nonneg_left ((maximum V _).2 _ _) hb)

theorem prior_example (eq : Bool) (h : Prior.Lower N a) :
    ∃ r ∈ priors eq N, a ≤ r := by
  obtain ⟨s,hn,hw,hv,hs,hp,hm,_,hh⟩ := h
  have hu : Nonempty (Prior.Cell s.L) := ⟨⟨⟨0,s.L_pos⟩,0⟩⟩
  have ha : Nonempty s.Letter := ⟨⟨0,s.L_pos⟩⟩
  let F := exactTask s.prior
  obtain ⟨e,d,he⟩ := (maximum s.hideLevel F).1
  refine ⟨_,⟨s.Letter,s.Letter,s.Reply,Prior.Cell s.L,Prior.Atom s.L,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,ha,ha,
    ⟨⟨0,⟨0,s.K_pos _⟩⟩⟩,hu,⟨⟨0,Nat.factorial_pos _⟩⟩,by simpa [Prior.Setup.Letter] using hn,
    s.showLevel,s.hideLevel,s.prior,hw,hv,⟨hs.2,fun _ => hs.1⟩,fun x => (hp x).le,hm,rfl⟩,?_⟩
  apply (le_div_iff₀ (best_pos hv (exact_law (fun x => (hp x).le) hm))).mpr
  have hi := hh e d
  rw [← exact_score,← exact_score] at hi
  rw [← he]
  exact hi.trans ((maximum s.showLevel F).2 _ _)

theorem prior_bounds (eq : Bool) (h : Prior.Large a N) :
    (1-4/a)*Prior.scale N ≤ priorMax eq N ∧ priorMax eq N ≤ (1+5/a)*Prior.scale N := by
  have := h.a_pos
  obtain ⟨hu,hl⟩ := Prior.explicit h
  exact interval (prior_cap eq hu (mul_nonneg (by positivity) h.scale_pos.le))
    (prior_example eq hl)

end Prediction
end Separation

#print axioms Separation.Prediction.prior_bounds
