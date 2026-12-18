import PredictionLimits
import Leading

/-! A one-call benchmark optimized over the noiseless message strategy
and the uniform code separately. Only k and the uniform code matter
in the outer maximum. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]


def perfect (n : ℕ) (i j : Fin (n+1)) : ℝ := if i = j then 1 else 0

def splitValue (W : X → Y → ℝ) (F : D → A → ℝ) (r : Split X Y) :=
  credit W r * best (perfect r.n) F

def single (W : X → Y → ℝ) (F : D → A → ℝ) :=
  sSup (Set.range (splitValue W F))

omit [Fintype D] in
theorem via_labels (r : Split X Y) (F : D → A → ℝ) (e : A → X) (d : Y → D) :
    pair (clear r) (combine F e d) = run (perfect r.n) F (r.send ∘ e) (d ∘ r.read) := by
  rw [collect]
  simp [run,perfect,clear,ite_mul]

def reassign (r : Split X Y) (e : X → Fin (r.n+1)) (d : Fin (r.n+1) → Y) : Split X Y :=
  {r with send := e, read := d}

theorem exact_labels (r : Split X Y) (F : Y → X → ℝ)
    (e : X → Fin (r.n+1)) (d : Fin (r.n+1) → Y) :
    pair (clear (reassign r e d)) F = run (perfect r.n) F e d := by
  rw [clear_pair]
  simp [reassign,perfect,run,ite_mul]

variable [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty Z]

omit [Nonempty A] [Nonempty D] [Fintype D] in
theorem chosen (W : X → Y → ℝ) (F : D → A → ℝ) :
    (∃ r, splitValue W F r = single W F) ∧ ∀ r, splitValue W F r ≤ single W F := by
  have := finite_splits X Y
  have : Nonempty (Split X Y) :=
    ⟨⟨0,width_pos _ _,fun _ => Classical.arbitrary _,fun _ => 0,
      fun _ => 0,fun _ => Classical.arbitrary _⟩⟩
  exact Causal.attained _

omit [Nonempty A] in
theorem benchmark_upper {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (hb : Bound N c) (hn : width X Y ≤ N)
    {W : X → Y → ℝ} {F : D → A → ℝ} (hw : valid W) (hf : ∀ d a, 0 ≤ F d a) :
    best W F ≤ c * single W F := by
  obtain ⟨e,d,he⟩ := (maximum W F).1
  obtain ⟨r,hr⟩ := hb hn W (combine F e d) hw.1 (combine_nn hf _ _)
  rw [collect,he,via_labels] at hr
  exact hr.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    ((maximum _ _).2 _ _) (credit_pos W hw.1 r)).trans ((chosen W F).2 r)) hc)

theorem benchmark_lower {W : X → Y → ℝ} {F : Y → X → ℝ} {c : ℝ}
    (h : ∀ r : Split X Y, c * (credit W r * pair (clear r) F) ≤ pair W F) :
    c * single W F ≤ best W F := by
  obtain ⟨r,hr⟩ := (chosen W F).1
  obtain ⟨e,d,he⟩ := (maximum (perfect r.n) F).1
  have hi := h (reassign r e d)
  rw [exact_labels,he] at hi
  rw [← hr]
  exact hi.trans ((maximum _ _).2 id id)

end Prediction
end Separation

#print axioms Separation.Prediction.benchmark_upper
#print axioms Separation.Prediction.benchmark_lower
