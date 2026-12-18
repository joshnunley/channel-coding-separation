import ChooseLower

/-! A sharp leading constant for the worst loss under an arbitrary change of prior. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

def Upper (N : ℕ) (c : ℝ) :=
  ∀ {A X Y U Z : Type} [Fintype A] [Nonempty A] [Fintype Y] [Fintype U] [Nonempty U]
    [Fintype Z], Fintype.card A ≤ N →
    ∀ (W : X → Y → ℝ) (V : U → Z → ℝ), valid W → valid V → Dominates V W →
    ∀ (p : A → ℝ), (∀ i, 0 ≤ p i) → ∀ (e : A → X) (g : Y → A),
    ∃ E D, success W p e g ≤ c * success V p E D

def Lower (N : ℕ) (c : ℝ) :=
  ∃ s : Setup, s.L ≤ N ∧ valid s.showLevel ∧ valid s.hideLevel ∧ same s.showLevel s.hideLevel ∧
    (∀ x, 0 < s.prior x) ∧ (∑ x, s.prior x) = 1 ∧ 0 < success s.showLevel s.prior id s.rep ∧
    ∀ (e : s.Letter → Cell s.L) (g : Atom s.L → s.Letter),
      c * success s.hideLevel s.prior e g ≤ success s.showLevel s.prior id s.rep

theorem explicit {a : ℝ} {N : ℕ} (h : Large a N) :
    Upper N ((1+5/a)*scale N) ∧ Lower N ((1-4/a)*scale N) := by
  constructor
  · intro A X Y U Z _ _ _ _ _ _ hs W V hw hv hd p hp e g
    obtain ⟨M,d,hm,hn,hb⟩ := h.choose_upper
    have hh : M^d ≤ ∑ j ∈ range (d+1), M^j :=
      single_le_sum (f := fun j => M^j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    obtain ⟨E,D,hc⟩ := messages hm (hs.trans (hn.trans hh)) W hw V hv hd p hp e g
    exact ⟨E,D,hc.trans (mul_le_mul_of_nonneg_right hb (success_nn V hv p hp _ _))⟩
  obtain ⟨s,hs,hc⟩ := h.choose_lower
  obtain ⟨hw,hv,hh,hp,hm,ht,he⟩ := s.prior_lower
  refine ⟨s,hs,hw,hv,hh,hp,hm,ht,fun e g => ?_⟩
  exact (mul_le_mul_of_nonneg_right hc
    (success_nn s.hideLevel hv s.prior (fun x => (hp x).le) e g)).trans (he e g)

theorem leading_one {ε : ℝ} (he : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
    Upper N ((1+ε)*scale N) ∧ Lower N ((1-ε)*scale N) := by
  let a := max 4 (5/ε)
  have ha : 4 ≤ a := le_max_left _ _
  have hp : 0 < a := by linarith
  have hb : 5/a ≤ ε := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ he).mp (le_max_right _ _))
  refine ⟨⌈exp (exp (a^4))⌉₊,fun N hn => ?_⟩
  have hh : exp (exp (a^4)) ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have ht := log_le_log (exp_pos _) hh
  rw [log_exp] at ht
  have hl := log_le_log (exp_pos _) ht
  rw [log_exp] at hl
  have h : Large a N := ⟨ha,hl⟩
  obtain ⟨hu,s,hs,hw,hv,hd,hq,hm,hp',ht'⟩ := explicit h
  constructor
  · intro A X Y U Z _ _ _ _ _ _ hA W V hw' hv' hd' p hp'' e g
    obtain ⟨E,D,hc⟩ := hu hA W V hw' hv' hd' p hp'' e g
    exact ⟨E,D,hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hb) h.scale_pos.le)
      (success_nn V hv' p hp'' E D))⟩
  refine ⟨s,hs,hw,hv,hd,hq,hm,hp',fun e g => ?_⟩
  have ht'' : 4 / a ≤ ε := (div_le_div_of_nonneg_right (by norm_num) hp.le).trans hb
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left ht'' 1) h.scale_pos.le)
    (success_nn _ hv _ (fun x => (hq x).le) e g)).trans (ht' e g)

end Prior
end Separation

#print axioms Separation.Prior.explicit
#print axioms Separation.Prior.leading_one
