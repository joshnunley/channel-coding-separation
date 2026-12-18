import GainKernel

/-! Integrate the elementary comparison functions on the three intervals. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Separation
namespace Lists


variable {a b : ℝ}

theorem tail_int (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => 1 / t^2) (Ioi a) ∧
    (∫ t in Ioi a, 1 / t^2) = 1/a := by
  have he : EqOn (fun t : ℝ => t ^ (-2:ℝ)) (fun t => 1/t^2) (Ioi a) := by
    intro t ht
    dsimp
    rw [rpow_neg (ha.trans ht).le,rpow_two,one_div]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) ha).congr_fun he measurableSet_Ioi,?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi he,integral_Ioi_rpow_of_lt (by norm_num) ha]
  norm_num [Real.rpow_neg_one]

theorem center_int (ha : 0 < a) (hb : a ≤ 1) :
    IntegrableOn (fun t : ℝ => 1 / t) (Ioc a 1) ∧
    (∫ t in Ioc a 1, 1 / t) = log (1/a) := by
  have he : ContinuousOn (fun t : ℝ => 1 / t) (Icc a 1) :=
    continuousOn_const.div continuousOn_id (fun _ h => (ha.trans_le h.1).ne')
  refine ⟨he.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
  rw [← intervalIntegral.integral_of_le hb,integral_one_div]
  rw [uIcc_of_le hb]
  exact fun h => ha.not_ge h.1

theorem scalar_int (hab : a ≤ b) (c : ℝ) :
    IntegrableOn (fun _ : ℝ => c) (Ioc a b) ∧
    (∫ _ in Ioc a b, c) = (b-a) * c := by
  refine ⟨integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top),?_⟩
  rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]

theorem window (ha : 0 < a) (hb : a ≤ 1) :
    IntegrableOn (fun t : ℝ => 1/t - 1 - a*(1/t^2)) (Ioc a 1) ∧
    log (1/a) - 2 ≤ ∫ t in Ioc a 1, 1/t - 1 - a*(1/t^2) := by
  obtain ⟨hf,hf'⟩ := center_int ha hb
  obtain ⟨hg,hg'⟩ := scalar_int hb 1
  obtain ⟨hh,hh'⟩ := tail_int ha
  have hj := hh.mono_set (Ioc_subset_Ioi_self (a := (1:ℝ)))
  have hk := Integrable.const_mul hj a
  refine ⟨(Integrable.sub (Integrable.sub hf hg) hk),?_⟩
  have hm : IntegrableOn (fun t : ℝ => 1/t-1) (Ioc a 1) := Integrable.sub hf hg
  rw [integral_sub hm hk,integral_sub hf hg,hf',hg',integral_const_mul]
  have hu : (∫ t in Ioc a 1, 1/t^2) ≤ 1/a := by
    rw [← hh']
    exact setIntegral_mono_set hh (Eventually.of_forall fun t => by change 0 ≤ 1/t^2; positivity)
      (Eventually.of_forall fun _ h => Ioc_subset_Ioi_self h)
  have hl := (le_div_iff₀ ha).mp hu
  linarith

end Lists
end Separation


#print axioms Separation.Lists.window
