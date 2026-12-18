import ChooseUpper

/-! Parameters for the lower example at every sufficiently large budget. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Large

variable {a : ℝ} {N : ℕ} (h : Large a N)
include h

theorem t_ge : 2*a ≤ log N := by nlinarith [h.big,h.par,h.t_bound]

theorem cap_le (s : Setup) (hM : log N ≤ s.M) (hr : s.r = a)
    (hd : (s.d:ℝ)+1 ≤ 2 * scale N) : s.cap ≤ 1+3/a := by
  have ha := h.a_pos
  have hw := h.w_pos
  have ht := h.t_pos
  have hm : 0 < (s.M:ℝ) := ht.trans_le hM
  have hs : s.ratio / (1-s.ratio) ≤ 2 * a / log N := by
    rw [Setup.ratio,hr,div_le_div_iff₀ (sub_pos.mpr (show a / s.M < 1 by rw [← hr]; exact s.ratio_lt)) ht]
    field_simp
    linarith [h.t_ge]
  have hq : ((s.d:ℝ)+1) * (s.ratio / (1-s.ratio)) ≤ 1/a := by
    calc
      _ ≤ 2 * scale N * (2 * a / log N) :=
        mul_le_mul hd hs (div_pos s.ratio_pos (sub_pos.mpr s.ratio_lt)).le
          (mul_pos (by norm_num) h.scale_pos).le
      _ ≤ _ := by
        unfold scale
        field_simp
        linarith [h.big]
  have hb : a/(a-1) ≤ 1+2/a := by
    have hp : 0 < a-1 := by linarith [h.par]
    field_simp
    linarith [h.par]
  rw [Setup.cap,hr]
  exact (add_le_add hb hq).trans (by apply le_of_eq; ring)

theorem choose_lower :
    ∃ s : Setup, s.L ≤ N ∧ (1-4/a) * scale N ≤ ((s.d:ℝ)+1) / s.cap := by
  have ha := h.a_pos
  have hw := h.w_pos
  have ht := h.t_pos
  let M := ⌈log N⌉₊
  have hm : log N ≤ M := Nat.le_ceil _
  have hp : 0 < (M:ℝ) := ht.trans_le hm
  have he := log_le_log ht hm
  have hg := hw.trans_le he
  let d := ⌊log N / log M⌋₊
  let s : Setup := ⟨M,d,a,by linarith [h.par],by linarith [h.t_ge]⟩
  refine ⟨s,?_,?_⟩
  · have hl : log ((M:ℝ)^d) ≤ log N := by
      rw [log_pow]
      exact (le_div_iff₀ hg).mp (Nat.floor_le (by positivity))
    have hh := (log_le_log_iff (by positivity : 0 < (M:ℝ)^d) h.N_pos).mp hl
    change M^d ≤ N
    exact_mod_cast hh
  have hd : (d:ℝ) ≤ scale N :=
    (Nat.floor_le (by positivity : 0 ≤ log N / log M)).trans
      (div_le_div_of_nonneg_left ht.le hw he)
  have hb : (d:ℝ)+1 ≤ 2 * scale N := by
    linarith [h.scale_ge,h.w_bound,h.par]
  have hu : log M ≤ log (log N) + 1 := by
    have hl : (M:ℝ) ≤ log N + 1 := (Nat.ceil_lt_add_one ht.le).le
    have hc := log_le_log hp (show (M:ℝ) ≤ log N * 2 by linarith [h.t_ge,h.par])
    rw [log_mul ht.ne' (by norm_num)] at hc
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hlo : (1-1/a) * scale N ≤ (d:ℝ)+1 := by
    refine le_trans ?_ (Nat.lt_floor_add_one (log N / log M)).le
    refine le_trans ?_ (div_le_div_of_nonneg_left ht.le hg hu)
    unfold scale
    field_simp
    linarith [h.w_bound]
  have hr : 0 ≤ 1-4/a := sub_nonneg.mpr ((div_le_one ha).mpr h.par)
  rw [le_div_iff₀ s.cap_pos]
  refine (mul_le_mul_of_nonneg_left (h.cap_le s hm rfl hb)
    (mul_nonneg hr h.scale_pos.le)).trans ?_
  rw [mul_right_comm]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ h.scale_pos.le) hlo
  field_simp
  linarith

end Large

end Prior
end Separation

#print axioms Separation.Prior.Large.t_ge
#print axioms Separation.Prior.Large.cap_le
#print axioms Separation.Prior.Large.choose_lower
