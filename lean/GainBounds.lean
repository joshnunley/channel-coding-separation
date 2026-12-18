import Window
import Mathlib.Analysis.Real.Pi.Bounds

/-! The leading coefficient and explicit errors at every positive size. -/
noncomputable section
open Real MeasureTheory Set Filter Topology
namespace Separation
namespace Lists


variable {N : ℕ} {a : ℝ}

theorem window_lower (hN : 0 < N) (ha : 0 < a) (hb : a ≤ 1)
    (h : a = 1/√(N:ℝ)) :
    log (1/a) - 2 ≤ ∫ t in Ioi 0, densityAt N t := by
  have hs : Ioc a 1 ⊆ Ioi 0 := fun t ht => ha.trans ht.1
  have hf := density_integrable N
  have hm := hf.mono_set hs
  obtain ⟨hg,hg'⟩ := window ha hb
  exact hg'.trans ((setIntegral_mono_on hg hm measurableSet_Ioc (fun t ht => by
    rw [h]
    exact center_floor hN (ha.trans ht.1))).trans (setIntegral_mono_set hf
      (Eventually.of_forall (density_nn N)) (Eventually.of_forall fun _ he => hs he)))

theorem window_upper (hN : 0 < N) (ha : 0 < a) (hb : a ≤ 1)
    (h : a = 1/√(N:ℝ)) :
    (∫ t in Ioi 0, densityAt N t) ≤ log (1/a) + 2 := by
  have hf := density_integrable N
  have h₁ := hf.mono_set (Ioc_subset_Ioi_self (a := a))
  have ht := hf.mono_set (Ioi_subset_Ioi ha.le)
  have h₂ := ht.mono_set (Ioc_subset_Ioi_self (a := (1:ℝ)))
  have h₃ := ht.mono_set (Ioi_subset_Ioi hb)
  rw [← Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi h₁ ht,← Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h₂ h₃]
  obtain ⟨hi,hi'⟩ := scalar_int ha.le √(N:ℝ)
  obtain ⟨hj,hj'⟩ := center_int ha hb
  obtain ⟨hk,hk'⟩ := tail_int zero_lt_one
  have hx := (setIntegral_mono_on h₁ hi measurableSet_Ioc
    (fun _ he => left_cap hN he.1)).trans_eq hi'
  have hy := (setIntegral_mono_on h₂ hj measurableSet_Ioc
    (fun _ he => center_cap hN (ha.trans he.1))).trans_eq hj'
  have hz := (setIntegral_mono_on h₃ hk measurableSet_Ioi
    (fun t _ => right_cap hN t)).trans_eq hk'
  rw [sub_zero,show a * √(N:ℝ) = 1 by rw [h,div_mul_cancel₀ _ (by positivity)]] at hx
  linarith

theorem gain_bounds (hN : 0 < N) :
    (log N/2 - 2)/√π ≤ gain N ∧ gain N ≤ (log N/2 + 2)/√π := by
  let a := 1/√(N:ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : a ≤ 1 := (div_le_one (by positivity)).mpr (one_le_sqrt.mpr (by exact_mod_cast hN))
  have he : log (1/a) = log N/2 := by
    rw [show 1/a = √(N:ℝ) by simp [a],log_sqrt (by positivity)]
  rw [gain_integral,← he]
  exact ⟨div_le_div_of_nonneg_right (window_lower hN ha hb rfl) (sqrt_nonneg _),
    div_le_div_of_nonneg_right (window_upper hN ha hb rfl) (sqrt_nonneg _)⟩

theorem separation (hN : 0 < N) (hl : 8 ≤ log N) :
    Tree.valid (report N) ∧ Tree.valid (cells N) ∧ Tree.same (report N) (cells N) ∧
      Tree.GuessGap (report N) (cells N) ((log N/2 - 2)/√π - 1) := by
  apply list_contrast hN _ (sub_le_sub (gain_bounds hN).1 le_rfl)
  rw [sub_pos,lt_div_iff₀ (sqrt_pos.mpr pi_pos)]
  nlinarith [Real.pi_lt_four,sq_sqrt pi_pos.le]

end Lists
end Separation


#print axioms Separation.Lists.gain_bounds
#print axioms Separation.Lists.separation
