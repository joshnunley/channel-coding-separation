import Cells

/-! A channel with k times the best uniform success equal to min(k,s). -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {L s k : ℕ}

theorem cold_eq (hs : 0 < s) (hk : 0 < k) :
    cold s k * ((k:ℝ)-1) = (k:ℝ) - min k s := by
  rcases (show 1 ≤ k from hk).eq_or_lt with h|h
  · subst k
    simp [min_eq_left (show 1 ≤ s from hs)]
  have ht : (1:ℝ) < k := by exact_mod_cast h
  exact div_mul_cancel₀ _ (by linarith)

theorem height_sum (hs : 0 < s) (c : Cell L) :
    (∑ z, height s c z) = (Nat.factorial L : ℝ) := by
  have he (z : Atom L) : height s c z = cold s (lengthAt c) +
      if covers c z then ((min (lengthAt c) s : ℕ):ℝ) - cold s (lengthAt c) else 0 := by
    unfold height
    split <;> ring
  simp_rw [he]
  rw [sum_add_distrib,cell_sum,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]
  have hk : 0 < lengthAt c := Nat.succ_pos _
  have hp : 0 < (lengthAt c:ℝ) := by exact_mod_cast hk
  have hx := cold_eq hs hk
  field_simp
  nlinarith

def plateau (L s : ℕ) (c : Cell L) (z : Atom L) :=
  height s c z / Nat.factorial L

theorem valid_plateau (L : ℕ) (hs : 0 < s) : valid (plateau L s) := by
  constructor
  · exact fun c z => div_nonneg (height_bounds hs c z).1 (atom_pos _).le
  intro c
  unfold plateau
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,height_sum hs,mul_inv_cancel₀ (atom_pos _).ne']

theorem scale_plateau (e : Fin k → Cell L) (g : Atom L → Fin k) :
    (Nat.factorial L : ℝ) * code (plateau L s) e g = ∑ z, height s (e (g z)) z := by
  rw [code,mul_sum]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (atom_pos L).ne'

theorem plateau_code (hs : 0 < s) (e : Fin k → Cell L) (g : Atom L → Fin k) :
    code (plateau L s) e g ≤ (min k s : ℕ) := by
  rcases le_or_gt k s with h|h
  · have hv := valid_plateau L hs
    rw [code_mean,min_eq_left h]
    calc
      _ ≤ ∑ i, ∑ z, plateau L s (e i) z := by
        refine sum_le_sum fun i _ => sum_le_sum fun z _ => ?_
        split
        · exact le_rfl
        exact hv.1 _ _
      _ = _ := by simp [hv.2]
  rw [min_eq_right h.le]
  apply le_of_mul_le_mul_left _ (atom_pos L)
  rw [scale_plateau]
  simpa [Atom] using sum_le_sum (s := univ) (fun z _ => (height_bounds hs (e (g z)) z).2)

end Prior
end Separation

#print axioms Separation.Prior.cold_eq
#print axioms Separation.Prior.height_sum
#print axioms Separation.Prior.valid_plateau
#print axioms Separation.Prior.scale_plateau
#print axioms Separation.Prior.plateau_code
