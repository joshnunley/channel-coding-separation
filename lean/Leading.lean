import Sharpness
import LogFactor

/-! Matching leading constants for the one-call benchmark as the width grows. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation

def Bound (N : ℕ) (c : ℝ) :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y],
    width X Y ≤ N → ∀ (W : X → Y → ℝ) (F : Y → X → ℝ),
    (∀ x y, 0 ≤ W x y) → (∀ y x, 0 ≤ F y x) →
    ∃ r : Split X Y, pair W F ≤ c * (credit W r * pair (clear r) F)

theorem bound_of_log (N : ℕ) {c : ℝ} (hc : 2 + log N / 2 ≤ c) : Bound N c := by
  intro X Y _ _ _ _ h W F hw hf
  obtain ⟨r,hr⟩ := one_upper W F hw hf
  have hp := width_pos X Y
  have ht := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)
  refine ⟨r,hr.trans (mul_le_mul_of_nonneg_right (by linarith [logarithmic _ hp]) ?_)⟩
  rw [clear_pair]
  exact mul_nonneg (credit_pos W hw r) (sum_nonneg fun _ _ => hf _ _)

theorem attained_mono {N : ℕ} {c d : ℝ} (h : Attained N c) (hle : d ≤ c) : Attained N d := by
  obtain ⟨X,Y,ix,iy,hx,hy,hs,W,g,hw,hm,hp,hr⟩ := h
  refine ⟨X,Y,ix,iy,hx,hy,hs,W,g,hw,hm,hp,fun r => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right hle ?_) (hr r)
  rw [clear_pair]
  refine mul_nonneg (credit_pos W hw r) (sum_nonneg (fun x _ => ?_))
  unfold table
  split
  · exact g.nonnegative x
  · exact le_rfl

theorem leading_half {ε : ℝ} (he : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Bound N ((1/2+ε) * log N) ∧ Attained N ((1/2-ε) * log N) := by
  let b := max 128 (max (2/ε) ((16-6*log (ε/6))/ε))
  refine ⟨⌈exp b⌉₊,fun N hn => ?_⟩
  have hp := log_le_log (exp_pos b) ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  rw [log_exp] at hp
  have hh := (max_le_iff.mp hp)
  have h1 : 128 ≤ log N := hh.1
  have h2 := (div_le_iff₀ he).mp (max_le_iff.mp hh.2).1
  have h3 := (div_le_iff₀ he).mp (max_le_iff.mp hh.2).2
  have ht : 0 < log N := by linarith
  refine ⟨bound_of_log _ (by linarith),attained_mono (sharpness _ h1) ?_⟩
  have hs := log_le_sub_one_of_pos (show 0 < ε/6 * log N by positivity)
  rw [log_mul (by positivity) ht.ne'] at hs
  linarith

end Separation

#print axioms Separation.bound_of_log
#print axioms Separation.attained_mono
#print axioms Separation.leading_half
