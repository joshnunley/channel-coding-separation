import ListEnergy

/-! Moments of the fraction included, directly from the two tensor
marginals. No distributional limit or independence heuristic. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ}

theorem first_count (N : ℕ) (p : ℝ) :
    (∑ s : Book N, prob p s * s.card) = (N:ℝ) * p := by
  have h := sum_congr (s₁ := univ) rfl (fun i : Fin N => fun _ => one p i)
  rw [sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  simp only [list_sum] at h
  simpa only [mul_comm] using h

theorem second_count (N : ℕ) (p : ℝ) :
    (∑ s : Book N, prob p s * (s.card:ℝ)^2) = N * (p - p^2 + N * p^2) := by
  have h (i : Fin N) : (∑ s : Book N, ∑ j : Fin N,
      if i ∈ s ∧ j ∈ s then prob p s else 0) = p - p^2 + N * p^2 := by
    rw [sum_comm]
    simp_rw [two]
    have hh (j : Fin N) : (if i = j then p else p^2) =
        (if i = j then p - p^2 else 0) + p^2 := by split <;> ring
    simp_rw [hh]
    simp [sum_add_distrib]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => h i)
  rw [sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at he
  rw [← he]
  refine sum_congr rfl fun s _ => ?_
  have hh (i : Fin N) :
      (∑ j : Fin N, if i ∈ s ∧ j ∈ s then prob p s else 0) =
      if i ∈ s then s.card * prob p s else 0 := by
    by_cases hi : i ∈ s <;> simp [hi]
  simp_rw [hh,list_sum]
  ring

theorem first (hN : 0 < N) (p : ℝ) :
    (∑ s : Book N, prob p s * size s) = p := by
  simp only [size,← mul_div_assoc,← sum_div,first_count]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem variance (hN : 0 < N) (p : ℝ) :
    (∑ s : Book N, prob p s * (p-size s)^2) = p * (1-p) / N := by
  have h (s : Book N) : prob p s * (p-size s)^2 =
      prob p s * p^2 - (prob p s * size s) * (2*p) +
      (prob p s * (s.card:ℝ)^2) / (N:ℝ)^2 := by
    unfold size
    ring
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_div,total,first hN,second_count]
  field_simp
  ring

end Lists
end Separation


#print axioms Separation.Lists.first
#print axioms Separation.Lists.variance
