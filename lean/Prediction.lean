import TeamOptimum
import ListUpper
import Priors

/-! Prediction probability over arbitrary observation and target sets,
optimized independently at both channels. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]


def law (F : D → A → ℝ) := (∀ d a, 0 ≤ F d a) ∧ (∑ a, ∑ d, F d a) = 1

def best (W : X → Y → ℝ) (F : D → A → ℝ) :=
  sSup (Set.range (fun p : (A → X) × (Y → D) => run W F p.1 p.2))

def combine (F : D → A → ℝ) (e : A → X) (d : Y → D) (y : Y) (x : X) :=
  ∑ a, if e a = x then F (d y) a else 0

omit [Fintype D] [Fintype Y] [Fintype X] in
theorem combine_nn {F : D → A → ℝ} (h : ∀ d a, 0 ≤ F d a) (e : A → X) (d : Y → D)
    (y : Y) (x : X) : 0 ≤ combine F e d y x := by
  refine sum_nonneg fun _ _ => ?_
  split
  · exact h _ _
  exact le_rfl

omit [Fintype D] [Fintype U] [Fintype Y] in
theorem regroup (F : D → A → ℝ) (e : A → X) (d : Y → D) (V : U → Z → ℝ)
    (f : X → U) (g : Z → Y) :
    run V (combine F e d) f g = run V F (f ∘ e) (d ∘ g) := by
  unfold run combine
  rw [sum_comm,sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  simp [mul_ite]

omit [Fintype D] in
theorem collect (F : D → A → ℝ) (e : A → X) (d : Y → D) (W : X → Y → ℝ) :
    pair W (combine F e d) = run W F e d :=
  regroup F e d W id id

def exactTask (p : A → ℝ) (d a : A) := if d = a then p d else 0

theorem exact_law {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) :
    law (exactTask p) := by
  refine ⟨fun d a => ?_,?_⟩
  · unfold exactTask
    split
    · exact hp _
    exact le_rfl
  simpa [exactTask] using hm

omit [Fintype X] in
theorem exact_score (W : X → Y → ℝ) (p : A → ℝ) (e : A → X) (d : Y → A) :
    run W (exactTask p) e d = Prior.success W p e d := by
  rw [run,sum_comm]
  simp [Prior.success,Prior.win,exactTask,mul_ite,mul_comm]

variable [Nonempty A] [Nonempty D] [Nonempty X] [Nonempty Y] [Nonempty U] [Nonempty Z]

omit [Nonempty Y] [Nonempty A] in
theorem maximum (W : X → Y → ℝ) (F : D → A → ℝ) :
    (∃ e d, run W F e d = best W F) ∧ ∀ e d, run W F e d ≤ best W F := by
  obtain ⟨⟨⟨e,d⟩,he⟩,h⟩ := Causal.attained
    (fun p : (A → X) × (Y → D) => run W F p.1 p.2)
  exact ⟨⟨e,d,he⟩,fun a b => h (a,b)⟩

omit [Nonempty Y] [Nonempty A] in
theorem best_pos {W : X → Y → ℝ} {F : D → A → ℝ} (hw : valid W) (hf : law F) :
    0 < best W F := by
  obtain ⟨e,d,_⟩ := (maximum W F).1
  have h (b : D) : (∑ a, F b a) ≤ best W F := by
    have he := (maximum W F).2 e (fun _ => b)
    simpa only [run,← sum_mul,hw.2,one_mul] using he
  have hh := sum_le_sum (s := univ) (fun b _ => h b)
  rw [sum_comm,hf.2,sum_const,nsmul_eq_mul] at hh
  by_contra! he
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (#(univ : Finset D))) he]

end Prediction
end Separation

#print axioms Separation.Prediction.collect
#print axioms Separation.Prediction.exact_score
#print axioms Separation.Prediction.best_pos
