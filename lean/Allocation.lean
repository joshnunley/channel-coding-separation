import Potential
import Bits

/-! A single price bounds the coverage for every distribution of a
    given number of rows among the geometrically spaced blocks. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

def point (t h : ℝ) (j : ℕ) := exp (t + j * h)

def spacing (h : ℝ) := 1 - exp (-h)

theorem spacing_pos {h : ℝ} (hh : 0 < h) : 0 < spacing h :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))

theorem response {z u : ℝ} (hz : 0 ≤ z) (hu : 0 < u) :
    1 - exp (-z) ≤ u * z + surplus u := by
  unfold surplus
  split
  · have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-z-log u)) hu.le
    rw [exp_sub, exp_log hu, mul_div_cancel₀ _ hu.ne'] at hh
    linarith
  · rename_i h
    linarith [mul_le_mul_of_nonneg_right (le_of_not_ge h) hz,add_one_le_exp (-z)]

theorem priced {x p : ℝ} (hx : 0 < x) (hp : 0 < p) (k : ℕ) :
    x * Graph.hit (x^2) k ≤ p * k + x * surplus (p*x) := by
  have hh := response (z := (k:ℝ)/x^2) (by positivity) (mul_pos hp hx)
  rw [Graph.hit,neg_div]
  apply (mul_le_mul_of_nonneg_left hh hx.le).trans
  rw [mul_add]
  exact le_of_eq (by field_simp)

theorem interval (t : ℝ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (j : ℕ) :
    (p * spacing h) * (point t h j * surplus (p * point t h j)) ≤
      potential (p * exp (-h) * point t h (j+1)) -
      potential (p * exp (-h) * point t h j) := by
  have hx : 0 < point t h j := exp_pos _
  have he : p * exp (-h) * point t h (j+1) = p * point t h j := by
    rw [mul_assoc,point,point,← exp_add,Nat.cast_succ]
    congr 2
    ring
  rw [he]
  have ht : p * exp (-h) * point t h j ≤ p * point t h j := by
    rw [mul_assoc, mul_left_comm]
    exact mul_le_of_le_one_left (mul_pos hp hx).le (exp_le_one_iff.mpr (by linarith))
  refine le_trans ?_ (accumulate (by positivity) ht)
  unfold spacing
  exact le_of_eq (by ring)

theorem sum_surplus (t : ℝ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (L : ℕ) :
    (∑ j : Fin L, point t h j * surplus (p * point t h j)) ≤ 1 / (4*p*spacing h) := by
  have ht := sum_le_sum (s := range L) (fun j _ => interval t hh hp j)
  rw [← mul_sum, sum_range_sub (fun j => potential (p * exp (-h) * point t h j))] at ht
  have hu := potential_pos (mul_pos (mul_pos hp (exp_pos (-h))) (exp_pos (t + (0:ℕ) * h)))
  have hv := potential_le (mul_pos (mul_pos hp (exp_pos (-h))) (exp_pos (t + L * h)))
  rw [Fin.sum_univ_eq_sum_range (fun j => point t h j * surplus (p * point t h j))]
  apply (le_div_iff₀ (mul_pos (by positivity) (spacing_pos hh))).mpr
  unfold point at ht ⊢
  linarith

theorem allocate (t : ℝ) {h p : ℝ} (hh : 0 < h) (hp : 0 < p) {L : ℕ} (k : Fin L → ℕ)
    {B : ℝ} (hk : ∑ j, (k j : ℝ) ≤ B) :
    (∑ j : Fin L, point t h j * Graph.hit ((point t h j)^2) (k j)) ≤ p * B + 1 / (4*p*spacing h) := by
  refine (sum_le_sum (s := (univ : Finset (Fin L))) fun j _ =>
    priced (x := point t h j) (exp_pos _) hp (k j)).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hk hp.le) (sum_surplus t hh hp L)

end Blocks
end Separation

#print axioms Separation.Blocks.spacing_pos
#print axioms Separation.Blocks.response
#print axioms Separation.Blocks.priced
#print axioms Separation.Blocks.interval
#print axioms Separation.Blocks.sum_surplus
#print axioms Separation.Blocks.allocate
