import IteratedLog

/-! Choose the number and growth rate of the groups for an arbitrary budget. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Large

variable {a : ℝ} {N : ℕ} (h : Large a N)
include h

theorem choose_small : ∃ M : ℕ, 0 < M ∧
    (1-1/a) * log (log N) ≤ log M ∧ (M:ℝ) ≤ 2 * scale N / a := by
  let t := log (N:ℝ)
  let w := log t
  have ht : 0 < t := h.t_pos
  have hw : 0 < w := h.w_pos
  have ha := h.a_pos
  let M := ⌈t / w^2⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (by positivity)
  refine ⟨M,hm,?_,?_⟩
  · refine le_trans ?_ (log_le_log (show 0 < t / w^2 by positivity) (Nat.le_ceil _))
    rw [log_div ht.ne' (pow_pos hw _).ne',log_pow]
    norm_num only [Nat.cast_ofNat]
    change (1-1/a) * w ≤ w - 2 * log w
    have hs : 2 * log w ≤ w / a := h.small_log
    linarith [show 1 / a * w = w / a by ring]
  · have hu : (M:ℝ) ≤ t / w^2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hb : 1 ≤ t / w^2 := (one_le_div (by positivity)).mpr h.square
    calc
      _ ≤ 2 * t / w^2 := by rw [mul_div_assoc]; linarith
      _ = 2 * scale N / w := by change _ = 2 * (t/w) / w; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by have := h.scale_pos; positivity) ha h.w_bound

theorem choose_upper :
    ∃ M d : ℕ, 0 < M ∧ N ≤ M^d ∧ (d:ℝ) + M ≤ (1+5/a) * scale N := by
  obtain ⟨M,hm,hl,hu⟩ := h.choose_small
  have ha := h.a_pos
  have hw := h.w_pos
  have ht := h.t_pos
  have hc : 0 < 1-1/a := sub_pos.mpr ((div_lt_one ha).mpr (by linarith [h.par]))
  have he : 0 < log (M:ℝ) := (mul_pos hc hw).trans_le hl
  let d := ⌈log N / log M⌉₊
  refine ⟨M,d,hm,?_,?_⟩
  · have hh : log N ≤ log ((M:ℝ)^d) := by
      rw [log_pow]
      exact (div_le_iff₀ he).mp (Nat.le_ceil _)
    have := (log_le_log_iff h.N_pos (show 0 < (M:ℝ)^d by positivity)).mp hh
    exact_mod_cast this
  have hd : (d:ℝ) ≤ log N / log M + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr : 1 ≤ (1+2/a)*(1-1/a) := by
    field_simp
    linarith [h.par]
  have hb : log N / log M ≤ (1+2/a)*scale N := by
    rw [div_le_iff₀ he]
    have hp : 0 < 1+2/a := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (mul_pos hp h.scale_pos).le)
    rw [show (1+2/a) * scale N * ((1-1/a)*log (log N)) =
      ((1+2/a)*(1-1/a)) * log N by unfold scale; field_simp]
    exact le_mul_of_one_le_left ht.le hr
  have hh : 1 ≤ scale N / a := (one_le_div ha).mpr (h.w_bound.trans h.scale_ge)
  calc
    _ ≤ (1+2/a)*scale N + scale N/a + 2*scale N/a :=
      add_le_add (hd.trans (add_le_add hb hh)) hu
    _ = _ := by ring

end Large

end Prior
end Separation

#print axioms Separation.Prior.Large.choose_small
#print axioms Separation.Prior.Large.choose_upper
