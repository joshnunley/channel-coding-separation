import FourCodes
import Prediction

/-! With one doubled prior mass, both optima can be bounded by row
estimates. A sender merely names the leaf in each of the two codes. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Four

variable {X Y : Type} [Fintype Y] {k : ℕ}


open Prior Prediction

def prior (i : Fin 4) : ℝ := if i = 0 then 2/5 else 1/5

theorem prior_law : (∀ i, 0 ≤ prior i) ∧ ∑ i, prior i = 1 := by
  constructor
  · intro i; unfold prior; split <;> norm_num
  norm_num [prior,Fin.sum_univ_succ]

theorem W_upper (e : Fin 4 → Fin 4) (d : Fin 7 → Fin 4) :
    success W prior e d ≤ 3/5 := by
  have h (y : Fin 7) :
      5 * win W prior e d y ≤ W (e (d y)) y + W (e 0) y := by
    by_cases hd : d y = 0
    · rw [win,hd,prior,if_pos rfl]
      linarith
    rw [win,prior,if_neg hd]
    linarith [W_checks.ok.1 (e 0) y]
  have hh := sum_le_sum (s := univ) fun y _ => h y
  rw [← mul_sum,sum_add_distrib,W_checks.ok.2] at hh
  have ht := (certified W_checks (show 0 < 4 by norm_num)).1 e d
  norm_num [code,target] at ht
  unfold success
  linarith

theorem V_excess (u : Fin 7) :
    (∑ z, max (2 * V u z - 1/2) 0) ≤ (1/2:ℝ) := by
  fin_cases u <;> norm_num [Fin.sum_univ_succ,V]

theorem V_upper (e : Fin 4 → Fin 7) (d : Fin 4 → Fin 4) :
    success V prior e d ≤ 1/2 := by
  have h (z : Fin 4) :
      5 * win V prior e d z ≤ 1/2 + max (2 * V (e 0) z - 1/2) 0 := by
    by_cases hd : d z = 0
    · rw [win,hd,prior,if_pos rfl]
      linarith [le_max_left (2 * V (e 0) z - 1/2) 0]
    rw [win,prior,if_neg hd]
    linarith [V_checks.caps (e (d z)) z,le_max_right (2 * V (e 0) z - 1/2) 0]
  have hh := sum_le_sum (s := univ) fun z _ => h z
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  unfold success
  linarith [V_excess (e 0)]

def send4 : Fin 4 → Fin 7 := ![3,4,5,6]

theorem W_value : Prediction.best W (exactTask prior) = 3/5 := by
  obtain ⟨e,d,he⟩ := (Prediction.maximum W (exactTask prior)).1
  apply le_antisymm
  · rw [← he,exact_score]
    exact W_upper e d
  apply le_trans _ ((Prediction.maximum W (exactTask prior)).2 id read4)
  rw [exact_score]
  norm_num [success,win,W,prior,read4,Fin.sum_univ_succ,Matrix.cons_val]
  norm_num [show (2:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 0 by decide]

theorem V_value : Prediction.best V (exactTask prior) = 1/2 := by
  obtain ⟨e,d,he⟩ := (Prediction.maximum V (exactTask prior)).1
  apply le_antisymm
  · rw [← he,exact_score]
    exact V_upper e d
  apply le_trans _ ((Prediction.maximum V (exactTask prior)).2 send4 id)
  rw [exact_score]
  norm_num [success,win,V,prior,send4,Fin.sum_univ_succ,Matrix.cons_val]
  all_goals norm_num [show (3:Fin 7) ≠ 0 by decide,show (4:Fin 7) ≠ 0 by decide,show (5:Fin 7) ≠ 0 by decide,show (6:Fin 7) ≠ 0 by decide]

end Four
end Separation

#print axioms Separation.Four.prior_law
#print axioms Separation.Four.W_value
#print axioms Separation.Four.V_value
