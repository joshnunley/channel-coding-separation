import LogSlope
import Mathlib.Tactic.LinearCombination

/-! A telescoping potential for allocating selected rows among blocks.
    Off the interval (0,1] the useful part is constant. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

def surplus (u : ℝ) := if u ≤ 1 then 1 - u + u * log u else 0

def primitive (u : ℝ) := u - 3/4 * u^2 + 1/2 * u^2 * log u

def potential (u : ℝ) := if u ≤ 1 then primitive u else 1/4

theorem at_one : primitive 1 = 1/4 := by norm_num [primitive]

theorem pay {u v : ℝ} (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1) :
    (v-u) * (1-v+v*log v) ≤ primitive v - primitive u := by
  have hp : 0 < v := hu.trans_le h
  have hs := log_slope ((one_le_div hu).mpr h)
  have he : slope (v/u) = 2*(v-u)/(v+u) := by unfold slope; field_simp
  rw [he,log_div hp.ne' hu.ne',div_le_iff₀ (by positivity)] at hs
  have ha : 0 ≤ (v-u)^3 := pow_nonneg (sub_nonneg.mpr h) _
  have hb : (v-u)^2 * (v+u) * log v ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos hp.le hv)
  unfold primitive
  apply le_of_mul_le_mul_right _ (show 0 < 4 * (v+u) by positivity)
  linear_combination ha + 2*u^2*hs + 2*hb

theorem primitive_le {u : ℝ} (hu : 0 < u) (h : u ≤ 1) :
    primitive u ≤ 1/4 := by
  have hh := pay hu h le_rfl
  rw [at_one,log_one] at hh
  linarith

theorem potential_le {u : ℝ} (hu : 0 < u) : potential u ≤ 1/4 := by
  unfold potential
  split
  · exact primitive_le hu ‹_›
  · exact le_rfl

theorem potential_pos {u : ℝ} (hu : 0 < u) : 0 ≤ potential u := by
  unfold potential
  split
  · rename_i h
    have hh := log_le_sub_one_of_pos (inv_pos.mpr hu)
    rw [log_inv] at hh
    have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg u)
    have he : u^2 * (u⁻¹-1) = u - u^2 := by field_simp
    rw [he] at ht
    unfold primitive
    nlinarith [mul_le_mul_of_nonneg_left h hu.le]
  · norm_num

theorem accumulate {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    (v-u) * surplus v ≤ potential v - potential u := by
  by_cases hv : v ≤ 1
  · rw [potential,potential,surplus,if_pos hv,if_pos hv,if_pos (h.trans hv)]
    exact pay hu h hv
  · rw [surplus,if_neg hv,mul_zero,potential,if_neg hv]
    exact sub_nonneg.mpr (potential_le hu)

end Blocks
end Separation

#print axioms Separation.Blocks.at_one
#print axioms Separation.Blocks.pay
#print axioms Separation.Blocks.primitive_le
#print axioms Separation.Blocks.potential_le
#print axioms Separation.Blocks.potential_pos
#print axioms Separation.Blocks.accumulate
