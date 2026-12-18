import Descendants

/-! No code exceeds a supporting line of the common profile. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {m k : ℕ}

theorem scaled_code (e : Fin k → Node m) (d : Leaf m → Fin k) :
    (b m : ℝ) * code (back m) e d = ∑ z, density (e (d z)) z := by
  rw [code,mul_sum]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (b_real m).ne'

theorem back_line (h : ℕ) (e : Fin k → Node m) (d : Leaf m → Fin k) :
    code (back m) e d ≤ offset h + grad h * k := by
  apply le_of_mul_le_mul_left _ (b_real m)
  rw [scaled_code]
  calc
    _ ≤ ∑ z : Leaf m, (offset h + ∑ i, max (density (e i) z - offset h) 0) := by
      refine sum_le_sum fun z _ => ?_
      have he : max (density (e (d z)) z - offset h) 0 ≤
          ∑ i, max (density (e i) z - offset h) 0 :=
        single_le_sum (f := fun i => max (density (e i) z - offset h) 0)
          (fun i _ => le_max_right _ _) (mem_univ (d z))
      linarith [le_trans (le_max_left _ _) he]
    _ = b m * offset h + ∑ i, ∑ z, max (density (e i) z - offset h) 0 := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,sum_comm]
    _ ≤ b m * offset h + ∑ _i : Fin k, (b m:ℝ) * grad h :=
      add_le_add le_rfl (sum_le_sum fun i _ => excess h (e i))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin]; ring

theorem back_upper (hk : 0 < k) (e : Fin k → Node m) (d : Leaf m → Fin k) :
    code (back m) e d ≤ curve m k := by
  rcases le_or_gt (b m) k with h|h
  · rw [curve_top m k h]
    apply le_of_mul_le_mul_left _ (b_real m)
    rw [scaled_code]
    simpa [Leaf] using (sum_le_sum (s := univ) (fun z _ => density_le (e (d z)) z))
  obtain ⟨t,ht,hl,hu⟩ := bracket hk h
  rw [curve_line ht hl hu]
  exact back_line _ _ _

end Tree
end Separation

#print axioms Separation.Tree.scaled_code
#print axioms Separation.Tree.back_line
#print axioms Separation.Tree.back_upper
