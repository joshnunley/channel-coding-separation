import Width

/-! Verification of all numerical hypotheses for the random blocks. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n e : ℝ}

theorem rate_lo (he : 0 < e) (h : e ≤ 1) : e^3 / 6 ≤ Graph.coeff e := by
  have hh := log_slope (show 1 ≤ 1+e by linarith)
  rw [slope,div_le_iff₀ (by positivity)] at hh
  have hr : e^2 / 3 ≤ Graph.rate e := by
    have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+e by positivity)
    have hg := mul_le_mul_of_nonneg_right (show 1+e+1 ≤ 3 by linarith)
      (Graph.rate_pos he).le
    unfold Graph.rate at *
    linarith
  have hm : e/2 ≤ e/(1+e) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  apply le_trans _ (mul_le_mul hr hm (by positivity) (Graph.rate_pos he).le)
  exact le_of_eq (by ring)

theorem inverse_lt (hn : 128 ≤ n) : 1/n < 1 :=
  (div_lt_iff₀ (by linarith : 0 < n)).mpr (by linarith)

theorem base_small (hn : 128 ≤ n) (j : ℕ) :
    Graph.base (K n j) (1/n) (Fin (size n j)) ≤ exp (-16*n) := by
  have hp : 0 < n := by linarith
  have hk := K_pos hp j
  have hc := rate_lo (by positivity : 0 < 1/n) (inverse_lt hn).le
  have h := mul_le_mul hc (size_lo n j) (by positivity) (Graph.coeff_pos (by positivity)).le
  have ht : 16 * n * K n j ≤ (1/n)^3/6 * (100*n^4*K n j) := by
    field_simp
    linarith [mul_pos hp hk]
  rw [Graph.base,Graph.scale,Fintype.card_fin,exp_le_exp]
  apply (div_le_iff₀ hk).mpr
  linarith

theorem small_tail (hn : 128 ≤ n) (j : Fin (count n)) :
    Graph.scale (Fin (size n j)) * Graph.base (K n j) (1/n) (Fin (size n j)) ≤ exp (-15*n) := by
  rw [Graph.scale,Fintype.card_fin]
  apply (mul_le_mul (each_size hn j) (base_small hn j) (exp_pos _).le (exp_pos n).le).trans
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

theorem good_block (hn : 128 ≤ n) (j : Fin (count n)) :
    ∃ A : Graph.Grid (Fin (size n j)), Graph.Good (K n j) (1/n) A := by
  have hp : 0 < n := by linarith
  have hk := K_pos hp j
  have hh := small_tail hn j
  have hu := (size_ge hn j).trans (each_size hn j)
  let inst : NeZero (size n j) := ⟨(size_pos hp j).ne'⟩
  apply Graph.existence _ hk (by positivity) (inverse_lt hn)
  · rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [K_min hp j]
  · apply hh.trans
    rw [show -15*n = -(15*n) by ring, exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [add_one_le_exp (15*n)])
  · have he := mul_le_mul hh hu hk.le (exp_pos _).le
    rw [← exp_add,show -15*n+n = -(14*n) by ring,exp_neg] at he
    rw [mul_assoc]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))
    rw [← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) hp]
    linarith [add_one_le_exp (14*n)]

end Blocks
end Separation

#print axioms Separation.Blocks.rate_lo
#print axioms Separation.Blocks.inverse_lt
#print axioms Separation.Blocks.base_small
#print axioms Separation.Blocks.small_tail
#print axioms Separation.Blocks.good_block
