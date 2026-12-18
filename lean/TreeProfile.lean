import TreeLaw

/-! The cost of transmitting k labels before dividing by k. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

def curve (m k : ℕ) := ∑ t : Fin (m+1), law m t * (min k (b t) : ℕ)
def offset (h : ℕ) := a h - grad h * b h

theorem curve_step (k m : ℕ) :
    curve (m+1) k = curve m k + grad m * (↑(min k (b (m+1))) - (min k (b m):ℕ) : ℝ) := by
  let u (t : ℕ) : ℝ := (min k (b t) : ℕ)
  unfold curve
  rw [expect (m+1) u,expect m u,sum_range_succ]
  simp [u,add_assoc]

theorem curve_top (m k : ℕ) (hk : b m ≤ k) : curve m k = a m := by
  induction m with
  | zero =>
    unfold curve
    rw [expect 0 (fun t => (min k (b t) : ℕ))]
    simp [show 1 ≤ k from hk]
  | succ m ih =>
    have h := (b_mono (Nat.le_succ m)).trans hk
    rw [curve_step,ih h,min_eq_right hk,min_eq_right h,grad_inc]
    ring

theorem curve_line {h m k : ℕ} (hm : h < m) (hl : b h ≤ k) (hu : k ≤ b (h+1)) :
    curve m k = offset h + grad h * k := by
  induction m,hm using Nat.le_induction with
  | base =>
    rw [curve_step,curve_top _ _ hl,min_eq_left hu,min_eq_right hl,offset]
    ring
  | succ m hm ih =>
    have hk := hu.trans (b_mono hm)
    rw [curve_step,ih,min_eq_left hk,min_eq_left (hk.trans (b_mono (Nat.le_succ _)))]
    ring

theorem bracket {m k : ℕ} (hk : 0 < k) (hm : k < b m) :
    ∃ h < m, b h ≤ k ∧ k ≤ b (h+1) := by
  induction m with
  | zero => simp at hm; omega
  | succ m ih =>
    rcases le_or_gt (b m) k with h|h
    · exact ⟨m,Nat.lt_succ_self _,h,hm.le⟩
    obtain ⟨i,hi,hs⟩ := ih h
    exact ⟨i,by omega,hs⟩

theorem offset_pos (h : ℕ) : 0 < offset h := by
  unfold offset grad
  rw [sub_pos,one_div,inv_mul_eq_div,div_lt_iff₀ (add_pos (a_pos _) (a_pos _)),← a_sq]
  nlinarith [mul_pos (a_pos h) (a_pos (h+1))]

theorem line_ge (h d : ℕ) : a d ≤ offset h + grad h * b d := by
  have hh : 0 ≤ (a d - a h) * (a d - a (h+1)) := by
    rcases le_or_gt d h with hd|hd
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (a_mono hd))
        (sub_nonpos.mpr (a_mono (by omega)))
    exact mul_nonneg (sub_nonneg.mpr (a_mono hd.le)) (sub_nonneg.mpr (a_mono hd))
  unfold offset grad
  rw [← a_sq,← a_sq]
  have hp := add_pos (a_pos h) (a_pos (h+1))
  field_simp
  linarith

theorem line_one (h : ℕ) : 1 ≤ offset h + grad h := by simpa using line_ge h 0

end Tree
end Separation

#print axioms Separation.Tree.curve_step
#print axioms Separation.Tree.curve_top
#print axioms Separation.Tree.curve_line
#print axioms Separation.Tree.bracket
#print axioms Separation.Tree.offset_pos
#print axioms Separation.Tree.line_ge
#print axioms Separation.Tree.line_one
