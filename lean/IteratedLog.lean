import Messages
import PriorLower

/-! Explicit finite control on the double-logarithmic scale. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

def scale (N : ℕ) := log N / log (log N)

structure Large (a : ℝ) (N : ℕ) : Prop where
  par : 4 ≤ a
  size : a^4 ≤ log (log N)

namespace Large

variable {a : ℝ} {N : ℕ} (h : Large a N)
include h

theorem a_pos : 0 < a := lt_of_lt_of_le (by norm_num) h.par

theorem big : 4*a^2 ≤ log (log N) := by
  have ha : 4 ≤ a^2 := by nlinarith [h.par]
  nlinarith [mul_le_mul_of_nonneg_left ha (sq_nonneg a),h.size]

theorem w_bound : a ≤ log (log N) := by nlinarith [h.big,h.par]
theorem w_pos : 0 < log (log N) := h.a_pos.trans_le h.w_bound

theorem N_pos : 0 < (N:ℝ) := by
  by_contra! h0
  have hw := h.w_pos
  rw [le_antisymm h0 (Nat.cast_nonneg _),log_zero,log_zero] at hw
  exact (lt_irrefl _) hw

theorem t_pos : 0 < log N := by
  by_contra! h0
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.cast_pos.mp h.N_pos
  have hh := h.w_pos
  rw [le_antisymm h0 (log_nonneg hn),log_zero] at hh
  exact (lt_irrefl _) hh

theorem small_log : 2 * log (log (log N)) ≤ log (log N) / a := by
  let w := log (log N)
  have hp : 0 < w := h.w_pos
  have ha := h.a_pos
  have hr : 4*a ≤ √w := by
    apply le_sqrt_of_sq_le
    unfold w
    nlinarith [h.size,mul_le_mul_of_nonneg_left (show 16 ≤ a^2 by nlinarith [h.par])
      (sq_nonneg a)]
  have he : log w = 2 * log (√w) := by
    have hn := (sqrt_pos_of_pos hp).ne'
    have hh := log_mul hn hn
    rw [mul_self_sqrt hp.le] at hh
    linarith
  change 2 * log w ≤ w / a
  rw [he,le_div_iff₀ ha]
  have hh := mul_le_mul_of_nonneg_right hr (sqrt_nonneg w)
  rw [mul_self_sqrt hp.le] at hh
  nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (sqrt_pos_of_pos hp)) ha.le]

theorem square : log (log N)^2 ≤ log N := by
  have hp := h.w_pos
  apply (log_le_log_iff (by positivity) h.t_pos).mp
  rw [log_pow]
  norm_num only [Nat.cast_ofNat]
  exact h.small_log.trans (div_le_self hp.le (by linarith [h.par]))

theorem scale_ge : log (log N) ≤ scale N := by
  rw [scale,le_div_iff₀ h.w_pos]
  simpa only [sq] using h.square

theorem scale_pos : 0 < scale N := h.w_pos.trans_le h.scale_ge

theorem t_bound : log (log N) ≤ log N := by
  linarith [log_le_sub_one_of_pos h.t_pos]

end Large

end Prior
end Separation

#print axioms Separation.Prior.Large.a_pos
#print axioms Separation.Prior.Large.big
#print axioms Separation.Prior.Large.w_bound
#print axioms Separation.Prior.Large.w_pos
#print axioms Separation.Prior.Large.N_pos
#print axioms Separation.Prior.Large.t_pos
#print axioms Separation.Prior.Large.small_log
#print axioms Separation.Prior.Large.square
#print axioms Separation.Prior.Large.scale_ge
#print axioms Separation.Prior.Large.scale_pos
#print axioms Separation.Prior.Large.t_bound
