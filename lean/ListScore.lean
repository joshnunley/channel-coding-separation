import ListEnergy

/-! The advantage of reporting the received list directly is an
explicit finite sum. Normalizing gives a genuine joint distribution. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ}

def gain (N : ℕ) := ∑ s : Book N, mix s * √(size s)

theorem total_reports (N : ℕ) : ∑ s : Book N, mix s * s.card = (N:ℝ) := by
  have h := sum_congr (s₁ := univ) rfl (fun x _ => (report_valid N).2 x)
  rw [sum_comm,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,mul_one] at h
  simp only [report,list_sum] at h
  simpa only [mul_comm] using h

theorem scale (s : Book N) :
    (s.card : ℝ) * √((N:ℝ)/s.card) = N * √(size s) := by
  rcases eq_or_lt_of_le (Nat.zero_le s.card) with h|h
  · simp [size,← h]
  have hN := h.trans_le (card_le s)
  rw [size,sqrt_div (by positivity),sqrt_div (by positivity)]
  have hp : 0 < √(s.card:ℝ) := by positivity
  have hq : 0 < √(N:ℝ) := by positivity
  field_simp
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),mul_comm]

theorem direct_score (N : ℕ) :
    pair (report N) reward = (gain N - 1) * N := by
  rw [pair,sum_comm,sub_mul,one_mul,gain,sum_mul]
  conv_rhs => rhs; rw [← total_reports N]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  have he (x : Fin N) : report N x s * reward s x =
      if x ∈ s then mix s * prize s else 0 := by
    by_cases h : x ∈ s <;> simp [report,reward,h]
  simp_rw [he]
  rw [list_sum,prize]
  linear_combination mix s * scale s

theorem list_contrast (hN : 0 < N) {r : ℝ} (hr : 0 < r) (hg : r ≤ gain N - 1) :
    valid (report N) ∧ valid (cells N) ∧ same (report N) (cells N) ∧
      GuessGap (report N) (cells N) r := by
  obtain ⟨h,h',hs⟩ := equal_profiles hN
  refine ⟨h,h',hs,?_⟩
  apply normalized h reward reward_nn
  · rw [direct_score]
    exact mul_pos (hr.trans_le hg) (by positivity)
  intro e d
  rw [direct_score]
  exact (mul_le_mul_of_nonneg_left (list_budget e d) hr.le).trans
    (mul_le_mul_of_nonneg_right hg (by positivity))

end Lists
end Separation


#print axioms Separation.Lists.direct_score
#print axioms Separation.Lists.list_contrast
