import PriorSup

/-! Actual limits of the extremal ratios, for equal profiles and for
one-sided dominance, with no upper bound on the larger alphabet. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

open Filter Topology

theorem log_grows : Tendsto (fun N : ℕ => log N) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scaled_limit {f g : ℕ → ℝ} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, 0 < g N ∧
      (c-ε) * g N ≤ f N ∧ f N ≤ (c+ε) * g N) :
    Tendsto (fun N => f N / g N) atTop (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h (ε/2) (by positivity)] with N hn
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(le_div_iff₀ hn.1).mpr hn.2.1,(div_le_iff₀ hn.1).mpr hn.2.2]

theorem prior_limit (eq : Bool) :
    Tendsto (fun N => priorMax eq N / Prior.scale N) atTop (𝓝 1) := by
  apply scaled_limit
  intro ε he
  obtain ⟨n,h⟩ := Prior.leading_one he
  filter_upwards [eventually_ge_atTop n,
    (tendsto_log_atTop.comp log_grows).eventually_ge_atTop (4^4)] with N hn ht
  have hs := (show Prior.Large 4 N from ⟨le_rfl,ht⟩).scale_pos
  obtain ⟨hu,hl⟩ := h N hn
  exact ⟨hs,interval (prior_cap eq hu (by positivity)) (prior_example eq hl)⟩

theorem list_limit (eq : Bool) :
    Tendsto (fun N => listMax eq N / log N) atTop (𝓝 (1/(2*√π))) := by
  apply scaled_limit
  intro ε he
  filter_upwards [eventually_gt_atTop 0,log_grows.eventually_ge_atTop 8,
    log_grows.eventually_ge_atTop ((2/√π+1)/ε)] with N hn ht hc
  have hh := (div_le_iff₀ he).mp hc
  obtain ⟨hl,hu⟩ := list_bounds eq hn ht
  have h₁ : (log N/2-2)/√π - 1 = 1/(2*√π)*log N - (2/√π+1) := by ring
  have h₂ : (log N/2+2)/√π + 1 = 1/(2*√π)*log N + (2/√π+1) := by ring
  rw [h₁] at hl
  rw [h₂] at hu
  exact ⟨by linarith,by linarith,by linarith⟩

end Prediction
end Separation

#print axioms Separation.Prediction.prior_limit
#print axioms Separation.Prediction.list_limit
