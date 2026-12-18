import FourPrices
import Mathlib.Data.Fin.VecNotation

/-! Integers number leaves 0 through 3. Nodes 0, 1--2, 3--6 are
respectively the root, parity classes and singleton leaves. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Four

variable {X Y : Type} [Fintype Y] {k : ℕ}


def W (x : Fin 4) (y : Fin 7) : ℝ :=
  if y = 0 then 1/2 else if y.val = x.val%2+1 ∨ y.val = x.val+3 then 1/4 else 0

def V (u : Fin 7) (z : Fin 4) : ℝ :=
  if u.val = 0 then 1/4 else
  if u.val < 3 then (if u.val = z.val%2+1 then 3/8 else 1/8)
  else (if u.val = z.val+3 then 1/2 else 1/6)

def front (y : Fin 7) : ℝ :=
  if y = 0 then 1/2 else if y.val < 3 then 1/4 else 0

def peak (y : Fin 7) : ℝ := if y = 0 then 1/2 else 1/4

def read4 : Fin 7 → Fin 4 := ![0,0,1,0,1,2,3]

set_option maxHeartbeats 1200000 in
theorem W_checks : Certificate W front peak := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y; unfold W; split_ifs <;> norm_num
  · intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ,W]
  · norm_num [Fin.sum_univ_succ,front]
  · intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ,W,front]
  · norm_num [Fin.sum_univ_succ,peak]
  · intro x y; unfold W peak; split_ifs <;> norm_num
  · refine ⟨![0,1],![0,0,1,0,1,0,0],?_⟩
    norm_num [code,Fin.sum_univ_succ,W,Matrix.cons_val]
  · refine ⟨![0,1,2],![0,0,1,0,1,2,0],?_⟩
    norm_num [code,Fin.sum_univ_succ,W,Matrix.cons_val,show (2:Fin 3) = Fin.succ 1 by decide]
    all_goals norm_num [show ![0,1,2] (2:Fin 3) = (2:Fin 4) by decide]
  refine ⟨id,read4,?_⟩
  norm_num [code,Fin.sum_univ_succ,W,read4,Matrix.cons_val]

set_option maxHeartbeats 1200000 in
theorem V_checks : Certificate V (fun _ => 1/4) (fun _ => 1/2) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y; unfold V; split_ifs <;> norm_num
  · intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ,V]
  · norm_num
  · intro x; fin_cases x <;> norm_num [Fin.sum_univ_succ,V]
  · norm_num
  · intro x y; unfold V; split_ifs <;> norm_num
  · refine ⟨![1,2],![0,1,0,1],?_⟩
    norm_num [code,Fin.sum_univ_succ,V,Matrix.cons_val]
    all_goals norm_num [show (2:Fin 7) ≠ 0 by decide]
  · refine ⟨![1,4,6],![0,1,0,2],?_⟩
    norm_num [code,Fin.sum_univ_succ,V,Matrix.cons_val,show (2:Fin 3) = Fin.succ 1 by decide]
    all_goals norm_num [show ![1,4,6] (2:Fin 3) = (6:Fin 7) by decide,show (4:Fin 7) ≠ 0 by decide,show (6:Fin 7) ≠ 0 by decide]
  refine ⟨![3,4,5,6],id,?_⟩
  norm_num [code,Fin.sum_univ_succ,V,Matrix.cons_val]
  all_goals norm_num [show (3:Fin 7) ≠ 0 by decide,show (4:Fin 7) ≠ 0 by decide,show (5:Fin 7) ≠ 0 by decide,show (6:Fin 7) ≠ 0 by decide]

theorem agree : valid W ∧ valid V ∧ same W V :=
  ⟨W_checks.ok,V_checks.ok,same_of_best W V
    fun _ hk => ⟨_,certified W_checks hk,certified V_checks hk⟩⟩

end Four
end Separation

#print axioms Separation.Four.agree
