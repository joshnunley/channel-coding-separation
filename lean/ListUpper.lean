import ListPrice
import GainBounds

/-! A converse for the entire class of dominating competitors and all
nonnegative games, with the same explicit leading coefficient. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ} {U Z : Type} [Fintype Z]
variable (V : U → Z → ℝ) (F : Book N → Fin N → ℝ)

theorem priced_sum (N : ℕ) (P : ℝ) :
    (∑ s : Book N, (s.card:ℝ) * (mix s * ((√((N:ℝ)/s.card)+1) * P))) =
    (N:ℝ) * ((gain N + 1) * P) := by
  have he (s : Book N) :
      (s.card:ℝ) * (mix s * ((√((N:ℝ)/s.card)+1) * P)) =
      (N * (mix s * √(size s)) + mix s * s.card) * P := by
    linear_combination mix s * P * scale s
  simp_rw [he]
  rw [← sum_mul,sum_add_distrib,← mul_sum,total_reports,gain]
  ring

theorem report_bound (hN : 0 < N) (hv : valid V) (hd : Dominates V (report N))
    (hf : ∀ s x, 0 ≤ F s x) {P : ℝ} (hp : 0 ≤ P) (hr : ∀ e d, run V F e d ≤ P) :
    pair (report N) F ≤ (gain N + 1) * P := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hN)
  rw [← priced_sum,← averaged_pair F,pair,sum_comm,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← list_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  unfold report
  split
  · rename_i h
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (marked_price V F hv hd hf hp hr h) (mix_nn s)
  simp

theorem gain_upper [Fintype U] (hN : 0 < N) (hv : valid V) (hd : Dominates V (report N))
    (hf : ∀ s x, 0 ≤ F s x) :
    ∃ e d, pair (report N) F ≤ (gain N + 1) * run V F e d := by
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  obtain ⟨u,v,_⟩ := order_upper (report N) V F (report_valid N) hv hd hf
  let _ : Nonempty ((Fin N → U) × (Z → Book N)) := ⟨(u,v)⟩
  obtain ⟨p,_,hp⟩ := exists_max_image univ
    (fun p : (Fin N → U) × (Z → Book N) => run V F p.1 p.2) univ_nonempty
  exact ⟨p.1,p.2,report_bound V F hN hv hd hf
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hv.1 _ _) (hf _ _))
    (fun e d => hp (e,d) (mem_univ _))⟩

theorem converse [Fintype U] (hN : 0 < N) (hv : valid V) (hd : Dominates V (report N))
    (hf : ∀ s x, 0 ≤ F s x) :
    ∃ e d, pair (report N) F ≤ ((log N/2+2)/√π + 1) * run V F e d := by
  obtain ⟨e,d,h⟩ := gain_upper V F hN hv hd hf
  exact ⟨e,d,h.trans (mul_le_mul_of_nonneg_right
    (add_le_add (gain_bounds hN).2 le_rfl)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (hv.1 _ _) (hf _ _)))⟩

end Lists
end Separation


#print axioms Separation.Lists.report_bound
#print axioms Separation.Lists.gain_upper
#print axioms Separation.Lists.converse
