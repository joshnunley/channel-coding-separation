import FourPrior
import BenchmarkOrder

/-! The same four-message experiment separates the best policy from the
credited benchmark. Compare with another channel to avoid a new search. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Four

variable {X Y : Type} [Fintype Y] {k : ℕ}


open Prediction

theorem benchmark : single W (exactTask prior) = 1/2 := by
  have hf := exact_law prior_law.1 prior_law.2
  refine le_antisymm ((benchmark_order V_checks.ok agree.2.2.2 hf.1).trans_eq V_value) ?_
  obtain ⟨e,d,h⟩ := W_checks.four
  let r : Split (Fin 4) (Fin 7) := ⟨3,by simp [width],e,d,id,fun _ => 0⟩
  have hc : 1/2 ≤ credit W r := by
    change 1/2 ≤ code W e d / ((3:ℕ)+1:ℝ)
    norm_num
    linarith
  have hs : 1 ≤ Prediction.best (perfect 3) (exactTask prior) := by
    refine le_trans ?_ ((Prediction.maximum _ _).2 id id)
    rw [exact_score]
    simp [Prior.success,Prior.win,perfect,prior_law.2]
  exact (hc.trans (le_mul_of_one_le_right (credit_pos W W_checks.ok.1 r) hs)).trans
    ((chosen W (exactTask prior)).2 r)

theorem example_four :
    valid W ∧ valid V ∧ (∀ k, 0 < k → Best W k (target k) ∧ Best V k (target k)) ∧
    law (exactTask prior) ∧ Prediction.best W (exactTask prior) = 3/5 ∧
    Prediction.best V (exactTask prior) = 1/2 ∧ single W (exactTask prior) = 1/2 :=
  ⟨W_checks.ok,V_checks.ok,fun _ h => ⟨certified W_checks h,certified V_checks h⟩,
    exact_law prior_law.1 prior_law.2,W_value,V_value,benchmark⟩

end Four
end Separation

#print axioms Separation.Four.example_four
