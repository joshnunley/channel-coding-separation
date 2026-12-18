import Coverage

/-! Optimize the common price in the bound on the list score. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}

def constant (n : ℝ) := (1+1/n)*√(n+1)

theorem unit_spacing (hp : 0 < n) : 1 / (n+1) ≤ spacing (1/n) := by
  have hh := add_one_le_exp (1/n)
  have hu := mul_le_mul_of_nonneg_left hh (exp_pos (-(1/n))).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hu
  have hv := mul_le_mul_of_nonneg_right hu hp.le
  rw [mul_assoc,add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hv
  rw [spacing,div_le_iff₀ (by positivity)]
  linarith

theorem unit_constant (hn : 128 ≤ n) : (constant n)^2 + 1 ≤ n + 5 := by
  have hp : 0 < n := by linarith
  rw [constant,mul_pow,sq_sqrt (by positivity)]
  field_simp
  nlinarith

theorem best_price (hp : 0 < n) {B : ℝ} (hb : 0 < B) :
    ∃ p : ℝ, 0 < p ∧ p * B + 1 / (4*p*spacing (1/n)) ≤ √(n+1) * √B := by
  let p := √(n+1) / (2*√B)
  have h : 0 < p := by unfold p; positivity
  refine ⟨p,h,?_⟩
  apply le_trans (add_le_add le_rfl (one_div_le_one_div_of_le
    (by positivity : 0 < 4*p*(1/(n+1))) (mul_le_mul_of_nonneg_left (unit_spacing hp)
      (by positivity : 0 ≤ 4*p))))
  unfold p
  apply le_of_eq
  field_simp
  nlinarith [sq_sqrt (show 0 ≤ n+1 by positivity),sq_sqrt hb.le]

theorem list_bound (hn : 128 ≤ n) {A : Family n} (ha : Valid A)
    (s : Finset (Side n)) {B : ℝ} (hb : 0 < B) (hs : (s.card:ℝ) ≤ B) :
    (∑ x, reward A s x) ≤ constant n * √B := by
  have hp : 0 < n := by linarith
  obtain ⟨p,hp',hh⟩ := best_price hp hb
  refine (coverage hn ha s).trans ?_
  rw [constant,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (allocate (start n) (by positivity : 0 < 1/n) hp' (fun j => (part s j).card)
    ((split_card s).le.trans hs)).trans hh

end Blocks
end Separation

#print axioms Separation.Blocks.unit_spacing
#print axioms Separation.Blocks.unit_constant
#print axioms Separation.Blocks.best_price
#print axioms Separation.Blocks.list_bound
