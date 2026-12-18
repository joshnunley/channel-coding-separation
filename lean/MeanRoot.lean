import SubsetMoments

/-! A uniform error of N^(-1/2) in the square root of a sample mean.
Two upper bounds apply in complementary ranges. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ} {p u t : ℝ}

def mean (N : ℕ) (p : ℝ) := ∑ s : Book N, prob p s * √(size s)

theorem size_nn (s : Book N) : 0 ≤ size s := by unfold size; positivity

theorem mean_nn (N : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ mean N p :=
  sum_nonneg fun s _ => mul_nonneg (prob_nn hp hp' s) (sqrt_nonneg _)

theorem short (hN : 0 < N) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    mean N p ≤ √(N:ℝ) * p := by
  have h (s : Book N) : √(size s) ≤ √(N:ℝ) * size s := by
    have hs : √(s.card:ℝ) ≤ s.card := by
      rcases eq_or_lt_of_le (Nat.zero_le s.card) with he|he
      · simp [← he]
      have ht : (1:ℝ) ≤ s.card := by exact_mod_cast he
      nlinarith [sq_sqrt (show (0:ℝ) ≤ s.card by positivity)]
    rw [size,sqrt_div (by positivity)]
    apply le_of_mul_le_mul_right _ (show 0 < √(N:ℝ) by positivity)
    rw [div_mul_cancel₀ _ (by positivity),mul_right_comm,← sq,sq_sqrt (by positivity),
      mul_div_cancel₀ _ (by positivity)]
    exact hs
  conv_rhs => rhs; rw [← first hN p]
  rw [mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h s) (prob_nn hp hp' _)

theorem tangent (hN : 0 < N) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 < t) (hs : p ≤ t^2) : mean N p ≤ t := by
  have h (s : Book N) :
      2*t*(prob p s * √(size s)) ≤ prob p s * size s + prob p s * t^2 := by
    rw [← mul_add,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (prob_nn hp hp' s)
    nlinarith [sq_sqrt (size_nn s),sq_nonneg (√(size s)-t)]
  have hh := sum_le_sum (s := univ) (fun s _ => h s)
  rw [← mul_sum,sum_add_distrib,← sum_mul,total,first hN] at hh
  unfold mean
  nlinarith

theorem root_error (hp : 0 ≤ p) (hu : 0 ≤ u) (ht : 0 ≤ t) :
    2*p*t*(√p-√u) ≤ (p-u)^2 + p*t^2 := by
  rcases le_total p u with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Real.sqrt_le_sqrt h))).trans (by positivity)
  have hh : √p * (√p-√u) ≤ p-u := by
    nlinarith [sq_sqrt hp,sq_sqrt hu,
      mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h) (sqrt_nonneg u)]
  calc
    _ = 2 * (√p*t) * (√p * (√p-√u)) := by
      rw [show 2 * (√p*t) * (√p * (√p-√u)) = 2*(√p)^2*t*(√p-√u) by ring,sq_sqrt hp]
    _ ≤ 2 * (√p*t) * (p-u) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ (p-u)^2 + (√p*t)^2 := by nlinarith [sq_nonneg (p-u-√p*t)]
    _ = _ := by rw [mul_pow,sq_sqrt hp]

theorem near_mean (hN : 0 < N) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    √p - 1 / √(N:ℝ) ≤ mean N p := by
  rcases hp.eq_or_lt with he|he
  · exact le_trans (by rw [← he,sqrt_zero]; simp) (mean_nn N hp hp')
  let a := 1 / √(N:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have h (s : Book N) :
      2*p*a*(prob p s * √p - prob p s * √(size s)) ≤
        prob p s * (p-size s)^2 + prob p s * (p*a^2) := by
    rw [← mul_add,← mul_sub,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (root_error hp (size_nn s) ha.le) (prob_nn hp hp' s)
  have hh := sum_le_sum (s := univ) (fun s _ => h s)
  rw [← mul_sum,sum_sub_distrib,← sum_mul,sum_add_distrib,← sum_mul,total,variance hN] at hh
  have hv : p * (1-p) / N ≤ p * a^2 := by
    rw [show a^2 = 1/(N:ℝ) by unfold a; rw [div_pow,one_pow,sq_sqrt (by positivity)]]
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*p*a by positivity)
  change 2*p*a*(√p-a) ≤ 2*p*a*(∑ s : Book N, prob p s * √(size s))
  linarith

end Lists
end Separation


#print axioms Separation.Lists.near_mean
#print axioms Separation.Lists.tangent
#print axioms Separation.Lists.short
