import Envelope
import Mathlib.Data.Fintype.Pi

/-! Independent bits. All sums are finite. We parameterize the probability
    of a missing edge by exp(-1/K), making block coverage exact. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Graph

variable {I : Type} [Fintype I]

def miss (K : ℝ) := exp (-1/K)

def hit (K : ℝ) (k : ℕ) := 1 - exp (-(k:ℝ)/K)

def coin (K : ℝ) (e : Bool) := if e then 1 - miss K else miss K

def weight (K : ℝ) (r : I → Bool) := ∏ i, coin K (r i)

def touches (s : Finset I) (r : I → Bool) : ℝ :=
  if ∀ i ∈ s, r i = false then 0 else 1

theorem touches_bound (s : Finset I) (r : I → Bool) :
    0 ≤ touches s r ∧ touches s r ≤ 1 := by
  unfold touches
  split <;> simp

theorem touches_empty (r : I → Bool) : touches ∅ r = 0 := by simp [touches]

theorem touches_single (i : I) (r : I → Bool) :
    touches {i} r = if r i then 1 else 0 := by cases h : r i <;> simp [touches,h]

variable {K : ℝ}

theorem hit_bounds (hk : 0 < K) (k : ℕ) : 0 ≤ hit K k ∧ hit K k ≤ 1 := by
  constructor
  · apply sub_nonneg.mpr
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hk.le)
  · exact sub_le_self _ (exp_pos _).le

theorem coin_pos (hk : 0 < K) (e : Bool) : 0 ≤ coin K e := by
  cases e
  · exact (exp_pos _).le
  · simpa [coin,hit,miss] using (hit_bounds hk 1).1

theorem weight_pos (hk : 0 < K) (r : I → Bool) : 0 ≤ weight K r :=
  prod_nonneg fun _ _ => coin_pos hk _

theorem norm (K : ℝ) : ∑ r : I → Bool, weight K r = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun _ : I => coin K)]
  simp [coin]

theorem miss_identity (K : ℝ) (s : Finset I) :
    ∑ r : I → Bool, weight K r * (1 - touches s r) = exp (-(s.card:ℝ)/K) := by
  let h (i : I) (b : Bool) : ℝ := if i ∈ s then (if b = false then 1 else 0) else 1
  have hh (r : I → Bool) : (∏ i, h i (r i)) = 1 - touches s r := by
    unfold h
    rw [prod_ite,prod_const_one,mul_one]
    simp only [filter_mem_eq_inter,univ_inter,prod_boole,touches]
    split <;> norm_num
  simp_rw [← hh,weight,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => coin K b * h i b)]
  have hc (i : I) : (∑ b : Bool, coin K b * h i b) = if i ∈ s then miss K else 1 := by
    by_cases hi : i ∈ s <;> simp [coin,h,hi]
  simp_rw [hc]
  rw [prod_ite,prod_const_one,mul_one,filter_mem_eq_inter,univ_inter,prod_const,miss,← exp_nat_mul]
  congr 1
  ring

theorem transform (K t : ℝ) (s : Finset I) :
    (∑ r : I → Bool, weight K r * exp (t * touches s r)) =
      1 + (exp t - 1) * hit K s.card := by
  have he (r : I → Bool) : weight K r * exp (t * touches s r) =
      exp t * weight K r - (exp t - 1) * (weight K r * (1 - touches s r)) := by
    unfold touches
    split <;> simp <;> ring
  simp_rw [he]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, norm,miss_identity,hit]
  ring

end Graph
end Separation

#print axioms Separation.Graph.touches_bound
#print axioms Separation.Graph.touches_empty
#print axioms Separation.Graph.touches_single
#print axioms Separation.Graph.hit_bounds
#print axioms Separation.Graph.coin_pos
#print axioms Separation.Graph.weight_pos
#print axioms Separation.Graph.norm
#print axioms Separation.Graph.miss_identity
#print axioms Separation.Graph.transform
