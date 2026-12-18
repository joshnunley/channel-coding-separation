import Link

/-! Binary trees with the low bits read first. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

def b (t : ℕ) : ℕ := 2^t
def a (t : ℕ) : ℝ := √(b t : ℝ)
abbrev Leaf (m : ℕ) := Fin (b m)
abbrev Node (m : ℕ) := Σ t : Fin (m+1), Leaf t.val

@[simp] theorem b_zero : b 0 = 1 := rfl
@[simp] theorem a_zero : a 0 = 1 := by simp [a]

theorem b_pos (t : ℕ) : 0 < b t := by unfold b; positivity
theorem b_real (t : ℕ) : 0 < (b t : ℝ) := by exact_mod_cast b_pos t
theorem a_pos (t : ℕ) : 0 < a t := sqrt_pos_of_pos (b_real t)
theorem a_sq (t : ℕ) : a t ^ 2 = b t := sq_sqrt (b_real t).le

theorem b_step (t : ℕ) : b (t+1) = b t * 2 := pow_succ _ _
theorem a_step (t : ℕ) : a (t+1) = a t * √2 := by
  simp [a,b_step,sqrt_mul]

theorem b_mono {s t : ℕ} (h : s ≤ t) : b s ≤ b t := Nat.pow_le_pow_right (by decide) h
theorem a_mono {s t : ℕ} (h : s ≤ t) : a s ≤ a t := sqrt_le_sqrt (Nat.cast_le.mpr (b_mono h))
theorem a_ge (t : ℕ) : 1 ≤ a t := a_zero ▸ a_mono (Nat.zero_le t)

theorem b_dvd {s t : ℕ} (h : s ≤ t) : b s ∣ b t := Nat.pow_dvd_pow 2 h

def cut (t i : ℕ) : Leaf t := ⟨i % b t,Nat.mod_lt _ (b_pos t)⟩

theorem cut_cut {t m : ℕ} (h : t ≤ m) (i : ℕ) :
    cut t (cut m i).val = cut t i := Fin.ext (Nat.mod_mod_of_dvd i (b_dvd h))

theorem prefix_sum {t m : ℕ} (h : t ≤ m) (F : Leaf t → ℝ) :
    (∑ x : Leaf m, F (cut t x.val)) = (b m : ℝ) / b t * ∑ y, F y := by
  obtain ⟨d,hd⟩ := b_dvd h
  change (∑ x : Fin (b m), F (cut t x.val)) = _
  rw [hd,Nat.cast_mul,mul_div_cancel_left₀ _ (b_real t).ne']
  rw [Nat.mul_comm (b t) d, ← Equiv.sum_comp (finProdFinEquiv : Fin d × Fin (b t) ≃ Fin (d * b t)),
    Fintype.sum_prod_type]
  have hh (i : Fin d) (j : Fin (b t)) : cut t (finProdFinEquiv (i,j)).val = j := by
    apply Fin.ext
    change (j.val + b t * i.val) % b t = j.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  simp_rw [hh]
  simp

theorem tree_count (m : ℕ) : Fintype.card (Node m) + 1 = 2 * b m := by
  simp only [Node,Leaf,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,b_step m]
    omega

end Tree
end Separation

#print axioms Separation.Tree.b_zero
#print axioms Separation.Tree.a_zero
#print axioms Separation.Tree.b_pos
#print axioms Separation.Tree.b_real
#print axioms Separation.Tree.a_pos
#print axioms Separation.Tree.a_sq
#print axioms Separation.Tree.b_step
#print axioms Separation.Tree.a_step
#print axioms Separation.Tree.b_mono
#print axioms Separation.Tree.a_mono
#print axioms Separation.Tree.a_ge
#print axioms Separation.Tree.b_dvd
#print axioms Separation.Tree.cut_cut
#print axioms Separation.Tree.prefix_sum
#print axioms Separation.Tree.tree_count
