import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Continuous mixing gives a finite, exact profile. Integration by
parts evaluates the mass of the event that a random set hits k points. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Separation
namespace Lists

def event (a t : ℝ) := 1 - exp (-a*t^2)
def kernel (a t : ℝ) := event a t / t^2
def boundary (a t : ℝ) := event a t / t

variable {a t : ℝ}

theorem event_nn (ha : 0 ≤ a) (t : ℝ) : 0 ≤ event a t :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
    (sq_nonneg t)))

theorem event_le (a t : ℝ) : event a t ≤ 1 :=
  sub_le_self _ (exp_pos _).le

theorem event_sq (a t : ℝ) : event a t ≤ a*t^2 := by
  unfold event
  linarith [add_one_le_exp (-a*t^2)]

theorem integrable_kernel (ha : 0 ≤ a) : IntegrableOn (kernel a) (Ioi 0) := by
  have hm : Measurable (kernel a) := by unfold kernel event; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),integrableOn_union]
  constructor
  · have h : IntegrableOn (fun _ : ℝ => a) (Ioc 0 1) :=
      integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [kernel,Real.norm_of_nonneg (div_nonneg (event_nn ha t) (sq_nonneg t))]
    exact (div_le_iff₀ (pow_pos ht.1 2)).mpr (event_sq _ _)
  · have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
      (show (0:ℝ) < 1 by norm_num)
    refine Integrable.mono' h hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := lt_trans zero_lt_one ht
    change ‖event a t / t^2‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (event_nn ha t) (sq_nonneg t)),rpow_neg ht'.le,rpow_two,
      ← one_div]
    exact div_le_div_of_nonneg_right (event_le _ _) (sq_nonneg _)

theorem continuous_boundary (ha : 0 ≤ a) :
    ContinuousWithinAt (boundary a) (Ici 0) 0 := by
  have hh : Tendsto (fun t : ℝ => a * t) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := a)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ici 0) (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id))
  change Tendsto _ _ (𝓝 (boundary a 0))
  rw [show boundary a 0 = 0 by simp [boundary]]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_nonneg (event_nn ha t) ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases (show 0 ≤ t from ht).eq_or_lt with rfl|h
  · simp [boundary]
  exact (div_le_iff₀ h).mpr (by simpa [sq,mul_assoc] using event_sq a t)

theorem zero_boundary (ha : 0 ≤ a) : Tendsto (boundary a) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using div_nonneg (event_nn ha t) ht.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change event a t / t ≤ t⁻¹
  rw [← one_div]
  exact div_le_div_of_nonneg_right (event_le _ _) ht.le

theorem derivative (a : ℝ) (ht : 0 < t) :
    HasDerivAt (boundary a) (2*a * exp (-a*t^2) - kernel a t) t := by
  have hh := (((((hasDerivAt_id' t).pow 2).const_mul (-a)).exp).const_sub 1).div
    (hasDerivAt_id' t) ht.ne'
  convert! hh using 1
  unfold kernel event
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem integral_kernel (ha : 0 ≤ a) :
    (∫ t in Ioi 0, kernel a t) = √π * √a := by
  rcases ha.eq_or_lt with rfl|hp
  · simp [kernel,event]
  have hg := (integrable_exp_neg_mul_sq hp).integrableOn (s := Ioi 0)
  have hc := integrable_kernel ha
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto (continuous_boundary ha)
    (fun _ ht => derivative a ht) ((Integrable.const_mul hg (2*a)).sub hc) (zero_boundary ha)
  rw [integral_sub (Integrable.const_mul hg _) hc,integral_const_mul, integral_gaussian_Ioi,
    sqrt_div Real.pi_pos.le,show boundary a 0 = 0 by simp [boundary]] at hh
  have ht : 2*a*(√π / √a / 2) = √π * √a := by
    field_simp
    rw [sq_sqrt hp.le]
  rw [ht] at hh
  linarith

end Lists
end Separation

#print axioms Separation.Lists.integrable_kernel
#print axioms Separation.Lists.integral_kernel
