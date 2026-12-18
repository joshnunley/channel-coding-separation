import PriceRatio

/-! The supremum over finite experiments. The flag requests equality
rather than one-sided domination of all uniform profiles. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]


def condition (eq : Bool) (W : X → Y → ℝ) (V : U → Z → ℝ) :=
  Dominates V W ∧ (eq = true → Dominates W V)

def games (eq : Bool) (W : X → Y → ℝ) : Set ℝ :=
  {r | ∃ (A D U Z : Type) (_ : Fintype A) (_ : Fintype D) (_ : Fintype U) (_ : Fintype Z),
    Nonempty A ∧ Nonempty D ∧ Nonempty U ∧ Nonempty Z ∧
    ∃ (V : U → Z → ℝ) (F : D → A → ℝ),
      valid V ∧ condition eq W V ∧ law F ∧ best W F / best V F = r}

def allGames (eq : Bool) (N : ℕ) : Set ℝ :=
  {r | ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y), Nonempty X ∧ Nonempty Y ∧
    width X Y ≤ N ∧ ∃ W : X → Y → ℝ, valid W ∧ r ∈ games eq W}

def listMax (eq : Bool) (N : ℕ) := sSup (games eq (Lists.report N))

def globalMax (eq : Bool) (N : ℕ) := sSup (allGames eq N)

theorem interval {S : Set ℝ} {a b : ℝ} (hu : ∀ r ∈ S, r ≤ b)
    (hl : ∃ r ∈ S, a ≤ r) : a ≤ sSup S ∧ sSup S ≤ b := by
  obtain ⟨r,hr,h⟩ := hl
  exact ⟨h.trans (le_csSup ⟨b,fun _ => hu _⟩ hr),csSup_le ⟨r,hr⟩ hu⟩

variable {N : ℕ}

theorem list_example (eq : Bool) (hN : 0 < N) (hl : 8 ≤ log N) :
    ∃ r ∈ games eq (Lists.report N), (log N/2-2)/√π - 1 ≤ r := by
  have hu : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨_,hv,hh,hg⟩ := Lists.separation hN hl
  have hc : Nonempty (Prior.Cell N) := ⟨⟨⟨0,hN⟩,0⟩⟩
  obtain ⟨F,hf,he⟩ := from_gap hv hg
  exact ⟨_,⟨Fin N,Lists.Book N,Prior.Cell N,Prior.Atom N,inferInstance,inferInstance,
    inferInstance,inferInstance,hu,inferInstance,hc,⟨⟨0,Nat.factorial_pos _⟩⟩,
    Lists.cells N,F,hv,⟨hh.2,fun _ => hh.1⟩,hf,rfl⟩,he⟩

theorem list_bounds (eq : Bool) (hN : 0 < N) (hl : 8 ≤ log N) :
    (log N/2-2)/√π - 1 ≤ listMax eq N ∧ listMax eq N ≤ (log N/2+2)/√π + 1 := by
  apply interval _ (list_example eq hN hl)
  rintro _ ⟨A,D,U,Z,_,_,_,_,_,_,_,_,V,F,hv,hc,hf,rfl⟩
  exact list_upper hN hv hc.1 hf

theorem global_bounds (eq : Bool) (hN : 0 < N) (hl : 8 ≤ log N) :
    (log N/2-2)/√π - 1 ≤ globalMax eq N ∧ globalMax eq N ≤ 2 + log N/2 := by
  apply interval
  · rintro _ ⟨X,Y,_,_,_,_,hs,W,hw,A,D,U,Z,_,_,_,_,_,_,_,_,V,F,hv,hc,hf,rfl⟩
    have ht := log_le_log (Nat.cast_pos.mpr (width_pos X Y)) (Nat.cast_le.mpr hs)
    exact (upper hw hv hc.1 hf).trans (by linarith)
  obtain ⟨r,hr,he⟩ := list_example eq hN hl
  exact ⟨r,⟨Fin N,Lists.Book N,inferInstance,inferInstance,⟨⟨0,hN⟩⟩,inferInstance,
    (Lists.width_lists N).le,Lists.report N,Lists.report_valid N,hr⟩,he⟩

end Prediction
end Separation

#print axioms Separation.Prediction.list_bounds
#print axioms Separation.Prediction.global_bounds
