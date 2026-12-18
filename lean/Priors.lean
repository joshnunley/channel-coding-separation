import Uniform

/-! Exact transmission with prior weights. Trials keep the receiver's rule outside one bin. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {A X Y : Type} [Fintype Y]

def win (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) (y : Y) :=
  p (D y) * W (E (D y)) y

def success (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) :=
  ∑ y, win W p E D y

def Opt (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) :=
  ∀ e d, success W p e d ≤ success W p E D

theorem optimum [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    (W : X → Y → ℝ) (p : A → ℝ) : ∃ E D, Opt W p E D := by
  obtain ⟨⟨E,D⟩,_,h⟩ := exists_max_image univ
    (fun r : (A → X) × (Y → A) => success W p r.1 r.2) univ_nonempty
  exact ⟨E,D,fun e d => h (e,d) (mem_univ _)⟩

theorem success_nn (W : X → Y → ℝ) (hw : valid W) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (E : A → X) (D : Y → A) : 0 ≤ success W p E D :=
  sum_nonneg fun _ _ => mul_nonneg (hp _) (hw.1 _ _)

theorem one_label (W : X → Y → ℝ) (hw : valid W) (p : A → ℝ)
    {E : A → X} {D : Y → A} (ho : Opt W p E D) (i : A) :
    p i ≤ success W p E D := by
  have he : success W p E (fun _ => i) = p i := by
    simp only [success,win,← mul_sum,hw.2,mul_one]
  exact he.ge.trans (ho E (fun _ => i))

def piece (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) (S : A → Prop) :=
  ∑ y, if S (D y) then win W p E D y else 0

def outside (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) (S : A → Prop) (y : Y) :=
  if S (D y) then 0 else win W p E D y

theorem outside_sum (W : X → Y → ℝ) (p : A → ℝ) (E : A → X) (D : Y → A) (S : A → Prop) :
    ∑ y, outside W p E D S y = success W p E D - piece W p E D S := by
  unfold outside success piece
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  split <;> simp

end Prior
end Separation

#print axioms Separation.Prior.optimum
#print axioms Separation.Prior.success_nn
#print axioms Separation.Prior.one_label
#print axioms Separation.Prior.outside_sum
