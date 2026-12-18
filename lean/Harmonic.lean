import Choices
import Residual

/-! The paired greedy bound, including the harmonic factor. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

def H (n : ℕ) : ℝ := ∑ i ∈ range n, ((i:ℝ)+1)⁻¹

theorem h_pos (n : ℕ) : 0 ≤ H n := sum_nonneg fun _ _ => by positivity

def width (X Y : Type) [Fintype X] [Fintype Y] := min (Fintype.card X) (Fintype.card Y)

variable [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) (F : Y → X → ℝ)

theorem zero_pair : pair (rest W (width X Y)) (rest F (width X Y)) = 0 := by
  rcases le_total (Fintype.card X) (Fintype.card Y) with he | he
  · simp only [pair, width, min_eq_left he, exhausted W le_rfl, zero_mul, sum_const_zero]
  · simp only [pair, width, min_eq_right he, exhausted F le_rfl, mul_zero, sum_const_zero]

theorem residual_bound (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) :
    pair W F ≤ 2 * ∑ i ∈ range (width X Y), gain W i * gain F i := by
  have hh := telescope W F (width X Y)
  rw [zero_pair,zero_add] at hh
  have ew : rest W 0 = W := by funext x y; simp [rest,cover,max_eq_left (hw x y)]
  have ef : rest F 0 = F := by funext y x; simp [rest,cover,max_eq_left (hf y x)]
  rwa [ew,ef] at hh

theorem gain_product (i : ℕ) :
    gain W i * gain F i ≤ ((i:ℝ)+1)⁻¹ * (score W (i+1) / ((i:ℝ)+1) * score F (i+1)) := by
  have hp : 0 < (i:ℝ)+1 := by positivity
  have h1 := gain_bound W i
  have h2 := gain_bound F i
  have hh := mul_le_mul h1 h2 (mul_nonneg hp.le (gain_pos F i))
    ((mul_nonneg hp.le (gain_pos W i)).trans h1)
  field_simp
  linarith

theorem harmonic (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) {M : ℝ}
    (bound : ∀ i < width X Y, score W (i+1) / ((i:ℝ)+1) * score F (i+1) ≤ M) :
    pair W F ≤ 2 * H (width X Y) * M := by
  refine (residual_bound W F hw hf).trans ?_
  rw [mul_assoc, H, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by norm_num)
  exact (gain_product W F i).trans
    (mul_le_mul_of_nonneg_left (bound i (mem_range.mp hi)) (by positivity))

end Separation

#print axioms Separation.h_pos
#print axioms Separation.zero_pair
#print axioms Separation.residual_bound
#print axioms Separation.gain_product
#print axioms Separation.harmonic
