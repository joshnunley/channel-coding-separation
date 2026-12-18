import Deviation

/-! Count exceptional sets without paying for the empty set. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Graph

variable {I : Type} [Fintype I]

def failures (K e : ℝ) (A : Grid I) := ∑ s ∈ (univ : Finset I).powerset, bad K e s A

def faults (K e : ℝ) (A : Grid I) := failures K e A + failures K e (tr A)

def Small (K e : ℝ) (A : Grid I) : Prop :=
  ∀ s : Finset I, degree s A ≤ (1+e) * scale I * hit K s.card

theorem failures_pos (K e : ℝ) (A : Grid I) : 0 ≤ failures K e A :=
  sum_nonneg fun _ _ => bad_pos _ _ _ _

theorem few {K e : ℝ} {A : Grid I} (hh : failures K e A < 1) : Small K e A := by
  intro s
  have hu := single_le_sum (f := fun s => bad K e s A) (fun _ _ => bad_pos _ _ _ _)
    (mem_powerset.mpr (subset_univ s))
  by_contra! h
  change bad K e s A ≤ failures K e A at hu
  rw [bad,if_pos h] at hu
  exact (not_le.mpr hh) hu

theorem empty_ok (K e : ℝ) (A : Grid I) : bad K e ∅ A = 0 := by
  simp [bad,degree,touches_empty,hit]

theorem total_series (I : Type) [Fintype I] (z : ℝ) :
    ∑ s ∈ (univ : Finset I).powerset, z ^ s.card = (1+z) ^ Fintype.card I := by
  simpa only [prod_const,card_univ] using
    (prod_one_add (s := (univ : Finset I)) (f := fun _ => z)).symm

variable {K e : ℝ}

theorem exceptions (hk : 0 < K) (he : 0 < e) (I : Type) [Fintype I] :
    (∑ A : Grid I, law K A * failures K e A) ≤ exp (scale I * base K e I) - 1 := by
  let z := base K e I
  let U := (univ : Finset I).powerset
  simp only [failures,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ s ∈ U, (z ^ s.card - if s = ∅ then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro s _
      by_cases hs : s = ∅
      · simp [hs,empty_ok]
      · rw [if_neg hs,sub_zero]
        exact first_tail hk he s
    _ = (1+z)^Fintype.card I - 1 := by
      rw [sum_sub_distrib,total_series]
      simp [U]
    _ ≤ _ := by
      rw [scale,exp_nat_mul]
      exact sub_le_sub (pow_le_pow_left₀ (add_nonneg zero_le_one (exp_pos _).le)
        (by rw [add_comm]; exact add_one_le_exp z) _) le_rfl

theorem exp_small {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1/2) : exp x - 1 ≤ 2*x := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (exp_pos x).le
  rw [← exp_add,add_neg_cancel,exp_zero] at hh
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h hx]

theorem both_sides (hk : 0 < K) (he : 0 < e) (I : Type) [Fintype I]
    (h : scale I * base K e I ≤ 1/2) :
    (∑ A : Grid I, law K A * faults K e A) ≤ 4 * (scale I * base K e I) := by
  simp only [faults,mul_add,sum_add_distrib]
  rw [symmetric K (failures K e)]
  linarith [(exceptions hk he I).trans (exp_small (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) h)]

end Graph
end Separation

#print axioms Separation.Graph.failures_pos
#print axioms Separation.Graph.few
#print axioms Separation.Graph.empty_ok
#print axioms Separation.Graph.total_series
#print axioms Separation.Graph.exceptions
#print axioms Separation.Graph.exp_small
#print axioms Separation.Graph.both_sides
