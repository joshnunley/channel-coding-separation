import Harmonic

/-! A prefix estimate for the geometric means of the greedy gains.
    Only the first sequence needs to be decreasing. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation

theorem squares {c u : ℕ → ℝ} {n : ℕ} (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, c (i+1) ≤ c i)
    (hs : ∀ j ≤ n, ∑ i ∈ range j, c i ≤ ∑ i ∈ range j, u i) :
    ∑ i ∈ range n, (c i)^2 ≤ ∑ i ∈ range n, (u i)^2 := by
  have hh : ∑ i ∈ range n, c i * c i ≤ ∑ i ∈ range n, c i * u i := by
    have eq (v : ℕ → ℝ) := sum_range_by_parts c v n
    simp only [smul_eq_mul] at eq
    rw [eq c,eq u]
    refine sub_le_sub (mul_le_mul_of_nonneg_left (hs n le_rfl) (hc _)) ?_
    apply sum_le_sum
    intro i hi
    rw [mem_range] at hi
    exact mul_le_mul_of_nonpos_left (hs _ (by omega)) (sub_nonpos.mpr (hd i))
  have hq := sum_nonneg (s := range n) (fun i _ => sq_nonneg (c i - u i))
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at hq
  simp only [← sq] at hh
  linarith

def increment (i : ℕ) := √((i:ℝ)+1) - √(i:ℝ)

def factor (n : ℕ) := 2 * ∑ i ∈ range n, (increment i)^2

theorem factor_pos (n : ℕ) : 0 ≤ factor n :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)

theorem increment_sum (n : ℕ) : ∑ i ∈ range n, increment i = √(n:ℝ) := by
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,sqrt_zero,sub_zero,increment]
    using sum_range_sub (fun i => √(i:ℝ)) n

theorem weighted {c : ℕ → ℝ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ∀ i, 0 ≤ c i) (hd : ∀ i, c (i+1) ≤ c i)
    (hs : ∀ j ≤ n, ∑ i ∈ range j, c i ≤ √((j:ℝ)*M)) :
    2 * ∑ i ∈ range n, (c i)^2 ≤ factor n * M := by
  have hh := squares (u := fun i => increment i * √M) (n := n) hc hd (by
    intro j hj
    rw [← sum_mul,increment_sum, ← sqrt_mul (Nat.cast_nonneg j)]
    exact hs j hj)
  simp only [mul_pow,sq_sqrt hM,← sum_mul] at hh
  rw [factor,mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

end Separation

#print axioms Separation.squares
#print axioms Separation.factor_pos
#print axioms Separation.increment_sum
#print axioms Separation.weighted
