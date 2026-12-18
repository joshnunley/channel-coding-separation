import Uniform

/-! The first channel reports the ancestor of a leaf at a random depth. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {m k : ℕ}

abbrev below (x : Leaf m) (y : Node m) : Prop := cut y.1 x.val = y.2

def forward (m : ℕ) (x : Leaf m) (y : Node m) :=
  if below x y then law m y.1 else 0

def test (m : ℕ) (y : Node m) (x : Leaf m) :=
  if below x y then a y.1 - 1 else 0

theorem test_nn (m : ℕ) (y : Node m) (x : Leaf m) : 0 ≤ test m y x := by
  unfold test
  split
  · exact sub_nonneg.mpr (a_ge _)
  · exact le_rfl

theorem valid_forward (m : ℕ) : valid (forward m) := by
  constructor
  · intro x y
    unfold forward
    split
    · exact law_nn _ _
    · exact le_rfl
  intro x
  rw [Fintype.sum_sigma]
  simpa [forward,below] using law_sum m

theorem forward_code (e : Fin k → Leaf m) (d : Node m → Fin k) :
    code (forward m) e d = ∑ t : Fin (m+1), law m t *
      ∑ y : Leaf t, if cut t (e (d ⟨t,y⟩)).val = y then (1:ℝ) else 0 := by
  unfold code
  rw [Fintype.sum_sigma]
  simp only [forward,below,mul_sum,mul_ite,mul_zero,mul_one]

theorem best_forward (m : ℕ) (hk : 0 < k) : Best (forward m) k (curve m k) := by
  constructor
  · intro e d
    rw [forward_code]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (law_nn _ _)
    exact count_le (fun i => cut t (e i).val) (fun y => d ⟨t,y⟩)
  let enc (i : Fin k) := cut m i.val
  let dec (y : Node m) : Fin k := ⟨y.2.val % k,Nat.mod_lt _ hk⟩
  refine ⟨enc,dec,?_⟩
  rw [forward_code]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (law_nn _ _)
  apply count_ge (fun i => cut t (enc i).val) (fun y => dec ⟨t,y⟩)
  intro y hy
  change cut t (cut m (y.val % k)).val = y
  rw [cut_cut (Nat.le_of_lt_succ t.isLt),Nat.mod_eq_of_lt hy]
  exact Fin.ext (Nat.mod_eq_of_lt y.isLt)

theorem direct (m : ℕ) :
    pair (forward m) (test m) = (b m : ℝ) * (m * rate) := by
  have he (x : Leaf m) : (∑ y, forward m x y * test m y x) = m * rate := by
    rw [Fintype.sum_sigma,← expected_gain]
    simp [forward,test,below,ite_mul,mul_ite]
  simp [pair,he,Leaf]

end Tree
end Separation

#print axioms Separation.Tree.test_nn
#print axioms Separation.Tree.valid_forward
#print axioms Separation.Tree.forward_code
#print axioms Separation.Tree.best_forward
#print axioms Separation.Tree.direct
