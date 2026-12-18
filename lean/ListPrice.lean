import BlockLists
import ListScore
import Order

/-! A competitor that wins all uniform-message comparisons can send
the index of a covering block. Random shifts are already eliminated
in the finite simulation theorem. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ} {U Z : Type} [Fintype Z]
variable (V : U → Z → ℝ) (F : Book N → Fin N → ℝ)

theorem marked_price (hv : valid V) (hd : Dominates V (report N))
    (hf : ∀ s x, 0 ≤ F s x) {P : ℝ} (hp : 0 ≤ P)
    (hr : ∀ e d, run V F e d ≤ P) {s : Book N} {x : Fin N} (hx : x ∈ s) :
    (N:ℝ) * averaged F s x ≤ (√((N:ℝ)/s.card)+1) * P := by
  have hm := card_pos.mpr ⟨x,hx⟩
  obtain ⟨n,hn,hmn,ht⟩ := blocks hm (card_le s)
  obtain ⟨f,g,hg,hc⟩ := block_cover hm (card_le s) ht
  obtain ⟨a,b,hab⟩ := (report_best (Nat.zero_lt_of_lt hn) (Nat.succ_pos n)).2
  rw [target,min_eq_left hn,Nat.cast_succ] at hab
  let r : Split (Fin N) (Book N) := ⟨n,by rw [width_lists]; exact hn,a,b,f,g⟩
  obtain ⟨e,d,he⟩ := simulate_code (report N) V (averaged F) hv (averaged_nn F hf) hd r
  have hl := he.trans (averaged_run F V hr e d)
  have hh : pair (clear r) (averaged F) = (N:ℝ) * averaged F s x := by
    rw [clear_pair]
    have eq (y : Fin N) : averaged F (r.read (r.send y)) y = averaged F s x :=
      balanced F (hg y) hx (hc _)
    simp_rw [eq]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hh] at hl
  apply le_trans _ (mul_le_mul_of_nonneg_right (rounding hm hmn) hp)
  let u := √((n:ℝ)+1)
  have hu : 0 < u := by unfold u; positivity
  have hs : 1/u ≤ credit (report N) r := by
    change 1/u ≤ code (report N) a b / ((n:ℝ)+1)
    apply le_trans _ (div_le_div_of_nonneg_right hab (by positivity))
    change 1/u ≤ u / ((n:ℝ)+1)
    rw [← show u^2 = (n:ℝ)+1 by exact sq_sqrt (by positivity)]
    field_simp
    exact le_rfl
  have hh' := (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (Nat.cast_nonneg N) (averaged_nn F hf s x))).trans hl
  rwa [one_div,inv_mul_le_iff₀ hu] at hh'

end Lists
end Separation


#print axioms Separation.Lists.marked_price
