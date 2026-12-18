import MeanRoot
import ListScore

/-! Upper bounds for small, intermediate and large scales. The
intermediate interval supplies the matching logarithmic lower term. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Separation
namespace Lists


variable {N : ℕ} {t : ℝ}

def densityAt (N : ℕ) (t : ℝ) := mean N (chance t) / t^2

theorem density_sum (N : ℕ) :
    densityAt N = fun t => ∑ s : Book N, raw s t * √(size s) := by
  funext t
  rw [densityAt,mean,Finset.sum_div]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s = ∅
  · simp [h,size]
  rw [raw,if_neg h,div_mul_eq_mul_div]

theorem density_integrable (N : ℕ) : IntegrableOn (densityAt N) (Ioi 0) := by
  rw [density_sum]
  exact integrable_finsetSum _ (fun s _ => Integrable.mul_const (raw_integrable s) _)

theorem gain_integral (N : ℕ) :
    gain N = (∫ t in Ioi 0, densityAt N t) / √π := by
  rw [gain,mixture,density_sum]

theorem density_nn (N : ℕ) (t : ℝ) : 0 ≤ densityAt N t :=
  div_nonneg (mean_nn _ (chance_bounds t).1 (chance_bounds t).2) (sq_nonneg _)

theorem chance_le (t : ℝ) : chance t ≤ t^2 := by simpa [chance] using event_sq 1 t

theorem root_chance (ht : 0 ≤ t) : t - t^2 ≤ √(chance t) := by
  have he : t^2/(1+t^2) ≤ chance t := by
    rw [chance,event,neg_one_mul,exp_neg]
    have h := one_div_le_one_div_of_le (show 0 < 1+t^2 by positivity)
      (show 1+t^2 ≤ exp (t^2) by linarith [add_one_le_exp (t^2)])
    rw [one_div,one_div] at h
    have h' : t^2/(1+t^2) = 1-(1+t^2)⁻¹ := by field_simp; ring
    linarith
  have hh : t^2/(1+t)^2 ≤ chance t := by
    exact le_trans (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (show 1+t^2 ≤ (1+t)^2 by nlinarith)) he
  calc
    _ ≤ t / (1+t) := (le_div_iff₀ (by positivity)).mpr (by nlinarith [pow_nonneg ht 3])
    _ = √(t^2/(1+t)^2) := by rw [← div_pow,sqrt_sq (by positivity)]
    _ ≤ _ := sqrt_le_sqrt hh

theorem left_cap (hN : 0 < N) (ht : 0 < t) : densityAt N t ≤ √(N:ℝ) := by
  rw [densityAt,div_le_iff₀ (by positivity)]
  exact (short hN (chance_bounds t).1 (chance_bounds t).2).trans
    (mul_le_mul_of_nonneg_left (chance_le t) (sqrt_nonneg _))

theorem center_cap (hN : 0 < N) (ht : 0 < t) : densityAt N t ≤ 1/t := by
  rw [densityAt,div_le_iff₀ (by positivity),show 1/t*t^2 = t by field_simp]
  exact tangent hN (chance_bounds t).1 (chance_bounds t).2 ht (chance_le t)

theorem right_cap (hN : 0 < N) (t : ℝ) : densityAt N t ≤ 1/t^2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  exact tangent hN (chance_bounds t).1 (chance_bounds t).2 zero_lt_one
    (by simpa using (chance_bounds t).2)

theorem center_floor (hN : 0 < N) (ht : 0 < t) :
    1/t - 1 - (1 / √(N:ℝ)) * (1/t^2) ≤ densityAt N t := by
  rw [densityAt,le_div_iff₀ (by positivity)]
  have he : (1/t - 1 - (1 / √(N:ℝ)) * (1/t^2))*t^2 =
      t - t^2 - 1 / √(N:ℝ) := by field_simp
  rw [he]
  exact le_trans (sub_le_sub (root_chance ht.le) le_rfl)
    (near_mean hN (chance_bounds t).1 (chance_bounds t).2)

end Lists
end Separation


#print axioms Separation.Lists.gain_integral
#print axioms Separation.Lists.center_floor
