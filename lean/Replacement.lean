import Priors

/-! A local replacement among the messages of an optimal code. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {A X Y I : Type} [Fintype Y] {M : ℕ}

def trialE (E : A → X) (S : A → Prop) (project : A → I)
    (e : Fin M × I → X) (j : Fin M) (a : A) :=
  if S a then e (j,project a) else E a

def trialD (D : Y → A) (tag : I → A)
    (d : Y → Fin M × I) (j : Fin M) (y : Y) :=
  if (d y).1 = j then tag (d y).2 else D y

omit [Fintype Y] in
theorem trial_gain (V : X → Y → ℝ) (hv : ∀ x y, 0 ≤ V x y) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    (E : A → X) (D : Y → A) (S : A → Prop)
    (tag : I → A) (project : A → I) (hs : ∀ i, S (tag i)) (hi : ∀ i, project (tag i) = i)
    {c : ℝ} (hc : ∀ i, c ≤ p (tag i)) (e : Fin M × I → X)
    (d : Y → Fin M × I) (j : Fin M) (y : Y) :
    outside V p E D S y + (if (d y).1 = j then c * V (e (d y)) y - outside V p E D S y else 0) ≤
      win V p (trialE E S project e j) (trialD D tag d j) y := by
  by_cases ht : (d y).1 = j
  · subst j
    simp only [if_true,add_sub_cancel,win,trialE,trialD,hs,hi,Prod.mk.eta]
    exact mul_le_mul_of_nonneg_right (hc _) (hv _ _)
  simp only [outside,win,trialE,trialD,if_neg ht,add_zero]
  by_cases h : S (D y)
  · rw [if_pos h]
    exact mul_nonneg (hp _) (hv _ _)
  simp [h]

theorem replacement (V : X → Y → ℝ) (hv : valid V) (p : A → ℝ) (hp : ∀ i, 0 ≤ p i)
    {E : A → X} {D : Y → A} (ho : Opt V p E D) (S : A → Prop)
    (tag : I → A) (project : A → I) (hs : ∀ i, S (tag i)) (hi : ∀ i, project (tag i) = i)
    {c : ℝ} (hc : ∀ i, c ≤ p (tag i)) (e : Fin M × I → X) (d : Y → Fin M × I) :
    c * (∑ y, V (e (d y)) y) ≤ success V p E D + ((M:ℝ)-1) * piece V p E D S := by
  have ht (j : Fin M) :=
    (sum_le_sum (s := univ) (fun y _ => trial_gain V hv.1 p hp E D S tag project hs hi hc e d j y)).trans
      (ho (trialE E S project e j) (trialD D tag d j))
  have hh := sum_le_sum (s := univ) (fun j _ => ht j)
  rw [sum_comm] at hh
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fintype.sum_ite_eq,sum_sub_distrib,← mul_sum,outside_sum] at hh
  linarith

end Prior
end Separation

#print axioms Separation.Prior.trial_gain
#print axioms Separation.Prior.replacement
