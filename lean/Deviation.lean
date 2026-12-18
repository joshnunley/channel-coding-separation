import Graphs

/-! Exponential upper tail for the number of vertices touched by a fixed set.
    When the proposed threshold is above the whole side the tail is empty. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Graph

variable {I : Type} [Fintype I]

def rate (e : ℝ) := (1+e) * log (1+e) - e

def coeff (e : ℝ) := rate e * (e / (1+e))

def bad (K e : ℝ) (s : Finset I) (A : Grid I) : ℝ :=
  if (1+e) * scale I * hit K s.card < degree s A then 1 else 0

variable {K e : ℝ}

theorem rate_pos (he : 0 < e) : 0 < rate e := by
  have ht : 0 < 1+e := by positivity
  have hh := log_lt_sub_one_of_pos (inv_pos.mpr ht)
    (ne_of_lt (inv_lt_one_of_one_lt₀ (by linarith : 1 < 1+e)))
  rw [log_inv] at hh
  have hu := mul_lt_mul_of_pos_left hh ht
  rw [mul_sub,mul_inv_cancel₀ ht.ne',mul_one] at hu
  unfold rate
  linarith

theorem coeff_pos (he : 0 < e) : 0 < coeff e :=
  mul_pos (rate_pos he) (div_pos he (by positivity))

theorem bad_pos (K e : ℝ) (s : Finset I) (A : Grid I) : 0 ≤ bad K e s A := by
  unfold bad
  split <;> simp

theorem markov (K : ℝ) (he : 0 < e) (s : Finset I) (A : Grid I) :
    bad K e s A ≤ exp (-(log (1+e)) * ((1+e) * scale I * hit K s.card)) *
      exp (log (1+e) * degree s A) := by
  unfold bad
  split
  · rename_i h
    rw [← exp_add,one_le_exp_iff,neg_mul,neg_add_eq_sub]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left h.le (log_nonneg (by linarith)))
  · exact (mul_pos (exp_pos _) (exp_pos _)).le

theorem chernoff (hk : 0 < K) (he : 0 < e) (s : Finset I) :
    (∑ A, law K A * bad K e s A) ≤ exp (-rate e * scale I * hit K s.card) := by
  let t := log (1+e)
  let c := exp (-t * ((1+e) * scale I * hit K s.card))
  have hh : 1 + (exp t - 1) * hit K s.card = 1 + e * hit K s.card := by
    rw [show exp t = 1+e from exp_log (by positivity)]
    ring
  have hu : 1 + e * hit K s.card ≤ exp (e * hit K s.card) := by
    rw [add_comm]
    exact add_one_le_exp _
  calc
    _ ≤ c * ∑ A, law K A * exp (t * degree s A) := by
      rw [mul_sum]
      refine sum_le_sum fun A _ => ?_
      rw [mul_left_comm c]
      exact mul_le_mul_of_nonneg_left (markov K he s A) (law_pos hk _)
    _ ≤ c * exp (e * hit K s.card) ^ Fintype.card I := by
      rw [mgf,hh]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (add_nonneg zero_le_one (mul_nonneg he.le (hit_bounds hk _).1)) hu _) (exp_pos _).le
    _ = _ := by
      unfold c t
      rw [← exp_nat_mul,← exp_add]
      congr 1
      unfold rate scale
      ring

theorem hit_lower (hk : 0 < K) (he : 0 < e) {k : ℕ}
    (h : (1+e) * hit K k < 1) : e / (1+e) * (k/K) ≤ hit K k := by
  have ht : e / (1+e) ≤ exp (-(k:ℝ)/K) := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold hit at h
    linarith
  have hh := mul_le_mul_of_nonneg_right ht (div_nonneg (Nat.cast_nonneg k) hk.le)
  have hu := mul_le_mul_of_nonneg_left (add_one_le_exp ((k:ℝ)/K)) (exp_pos (-(k:ℝ)/K)).le
  rw [← exp_add, neg_div,neg_add_cancel,exp_zero] at hu
  unfold hit
  rw [neg_div] at hh ⊢
  linarith

def base (K e : ℝ) (I : Type) [Fintype I] := exp (-coeff e * scale I / K)

theorem first_tail (hk : 0 < K) (he : 0 < e) (s : Finset I) :
    (∑ A, law K A * bad K e s A) ≤ base K e I ^ s.card := by
  by_cases hh : (1+e) * hit K s.card < 1
  · apply (chernoff hk he s).trans
    rw [base,← exp_nat_mul]
    apply exp_le_exp.mpr
    have hu := mul_le_mul_of_nonneg_left (hit_lower hk he hh)
      (mul_nonneg (rate_pos he).le (show 0 ≤ scale I from Nat.cast_nonneg _))
    unfold coeff
    simp only [div_eq_mul_inv] at hu ⊢
    linarith
  · have h (A : Grid I) : bad K e s A = 0 := by
      have ht := mul_le_mul_of_nonneg_right (le_of_not_gt hh)
        (show 0 ≤ scale I from Nat.cast_nonneg _)
      exact if_neg (by linarith [degree_le s A])
    simp only [h,mul_zero,sum_const_zero]
    exact pow_nonneg (exp_pos _).le _

end Graph
end Separation

#print axioms Separation.Graph.rate_pos
#print axioms Separation.Graph.coeff_pos
#print axioms Separation.Graph.bad_pos
#print axioms Separation.Graph.markov
#print axioms Separation.Graph.chernoff
#print axioms Separation.Graph.hit_lower
#print axioms Separation.Graph.first_tail
