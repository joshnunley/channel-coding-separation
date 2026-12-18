import Priors

/-! A finite uniform experiment with k equal cells for every k up to L. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

abbrev Atom (L : ℕ) := Fin (Nat.factorial L)
abbrev Cell (L : ℕ) := Σ i : Fin L, Fin (i.val+1)

def residue (k i : ℕ) (h : 0 < k) : Fin k := ⟨i%k,Nat.mod_lt i h⟩

theorem mod_sum {k n : ℕ} (hk : 0 < k) (h : k ∣ n) (F : Fin k → ℝ) :
    (∑ x : Fin n, F (residue k x.val hk)) = (n:ℝ) / k * ∑ y, F y := by
  obtain ⟨d,rfl⟩ := h
  rw [Nat.cast_mul,mul_div_cancel_left₀ _ (show (k:ℝ) ≠ 0 by positivity)]
  rw [Nat.mul_comm k d, ← Equiv.sum_comp (finProdFinEquiv : Fin d × Fin k ≃ Fin (d * k)),
    Fintype.sum_prod_type]
  have hh (i : Fin d) (j : Fin k) : residue k (finProdFinEquiv (i,j)).val hk = j := by
    apply Fin.ext
    change (j.val + k * i.val) % k = j.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  simp_rw [hh]
  simp

variable {L : ℕ}

def lengthAt (c : Cell L) := c.1.val + 1
abbrev covers (c : Cell L) (z : Atom L) :=
  residue (c.1.val+1) z.val (Nat.succ_pos _) = c.2

theorem atom_pos (L : ℕ) : 0 < (Nat.factorial L : ℝ) := by exact_mod_cast Nat.factorial_pos L

theorem cell_sum (c : Cell L) (v : ℝ) :
    (∑ z : Atom L, if covers c z then v else 0) = (Nat.factorial L:ℝ) / lengthAt c * v := by
  have hh := mod_sum (Nat.succ_pos c.1.val) (Nat.dvd_factorial (Nat.succ_pos _) c.1.isLt)
    (fun i => if i = c.2 then v else 0)
  simpa [covers,lengthAt] using hh

def cold (s k : ℕ) := ((k:ℝ) - min k s) / ((k:ℝ)-1)

theorem cold_bounds {k s : ℕ} (hk : 0 < k) (hs : 0 < s) :
    0 ≤ cold s k ∧ cold s k ≤ 1 := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq : (1:ℝ) ≤ (min k s : ℕ) := by exact_mod_cast lt_min hk hs
  have hm : ((min k s : ℕ):ℝ) ≤ k := Nat.cast_le.mpr (min_le_left _ _)
  unfold cold
  refine ⟨div_nonneg (by linarith) (by linarith),?_⟩
  rcases hp.eq_or_lt with h|h
  · rw [← h,sub_self,div_zero]; norm_num
  exact (div_le_one (by linarith)).mpr (by linarith)

def height (s : ℕ) (c : Cell L) (z : Atom L) :=
  if covers c z then ((min (lengthAt c) s : ℕ) : ℝ) else cold s (lengthAt c)

theorem height_bounds {s : ℕ} (hs : 0 < s) (c : Cell L) (z : Atom L) :
    0 ≤ height s c z ∧ height s c z ≤ s := by
  unfold height
  split
  · exact ⟨by positivity, Nat.cast_le.mpr (min_le_right _ _)⟩
  have ht := cold_bounds (show 0 < lengthAt c from Nat.succ_pos _) hs
  exact ⟨ht.1,ht.2.trans (by exact_mod_cast hs)⟩

end Prior
end Separation

#print axioms Separation.Prior.mod_sum
#print axioms Separation.Prior.atom_pos
#print axioms Separation.Prior.cell_sum
#print axioms Separation.Prior.cold_bounds
#print axioms Separation.Prior.height_bounds
