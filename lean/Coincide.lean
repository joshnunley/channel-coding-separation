import Refine

/-! The entire uniform success profiles coincide, including sizes above the alphabet. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

theorem leaves_attain {m k : ℕ} (hk : b m ≤ k) :
    ∃ (e : Fin k → Node m) (d : Leaf m → Fin k), curve m k ≤ code (back m) e d := by
  let e (i : Fin k) : Node m := ⟨⟨m,Nat.lt_succ_self _⟩,cut m i.val⟩
  let d : Leaf m → Fin k := Fin.castLE hk
  refine ⟨e,d,?_⟩
  have h (z : Leaf m) : density (e (d z)) z = a m := if_pos rfl
  apply le_of_mul_le_mul_left _ (b_real m)
  rw [scaled_code,curve_top m k hk]
  simp [h,Leaf]

theorem best_back (m : ℕ) {k : ℕ} (hk : 0 < k) : Best (back m) k (curve m k) := by
  refine ⟨back_upper hk,?_⟩
  rcases le_or_gt (b m) k with h|h
  · exact leaves_attain h
  obtain ⟨t,ht,hl,hu⟩ := bracket hk h
  exact ⟨_,_,(refine_attains ht hl hu).ge⟩

theorem identical (m : ℕ) : same (forward m) (back m) := by
  apply same_of_best
  intro k hk
  exact ⟨curve m k,best_forward m hk,best_back m hk⟩

end Tree
end Separation

#print axioms Separation.Tree.leaves_attain
#print axioms Separation.Tree.best_back
#print axioms Separation.Tree.identical
