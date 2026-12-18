import Bias

/-! A joint distribution. The sender sees x and the receiver guesses y. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {X Y U Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

def GuessGap (W : X → Y → ℝ) (V : U → Z → ℝ) (r : ℝ) :=
  ∃ F : Y → X → ℝ, (∀ y x, 0 ≤ F y x) ∧ (∑ x, ∑ y, F y x) = 1 ∧
    0 < pair W F ∧ ∀ (e : X → U) (d : Z → Y), r * run V F e d ≤ pair W F

theorem normalized {W : X → Y → ℝ} {V : U → Z → ℝ} {r : ℝ}
    (hw : valid W) (F : Y → X → ℝ) (hf : ∀ y x, 0 ≤ F y x) (hp : 0 < pair W F)
    (he : ∀ e d, r * run V F e d ≤ pair W F) : GuessGap W V r := by
  let c := ∑ x, ∑ y, F y x
  have hc : 0 < c := by
    apply hp.trans_le
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    have ht : W x y ≤ 1 := by
      rw [← hw.2 x]
      exact single_le_sum (f := W x) (fun z _ => hw.1 x z) (mem_univ y)
    exact mul_le_of_le_one_left (hf _ _) ht
  let G := fun y x => c⁻¹ * F y x
  have ha : pair W G = c⁻¹ * pair W F := by
    simp only [pair,G,mul_sum,mul_left_comm c⁻¹]
  refine ⟨G,fun y x => mul_nonneg (inv_pos.mpr hc).le (hf _ _),?_,?_,?_⟩
  · simp only [G,← mul_sum]
    exact inv_mul_cancel₀ hc.ne'
  · rw [ha]
    exact mul_pos (inv_pos.mpr hc) hp
  intro e d
  have hb : run V G e d = c⁻¹ * run V F e d := by
    simp only [run,G,mul_sum,mul_left_comm c⁻¹]
  rw [ha,hb,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he e d) (inv_pos.mpr hc).le

theorem contrast {m : ℕ} (hm : 0 < m) :
    valid (forward m) ∧ valid (back m) ∧ same (forward m) (back m) ∧
    GuessGap (forward m) (back m) (m * (√2 - 1)^2) := by
  refine ⟨valid_forward m,valid_back m,identical m,?_⟩
  have ht : 0 < (m:ℝ) * rate := mul_pos (by positivity) rate_pos
  apply normalized (valid_forward m) (test m) (test_nn m)
  · rw [direct]
    exact mul_pos (b_real _) ht
  intro e d
  rw [direct,mul_comm (b m:ℝ)]
  exact mul_le_mul_of_nonneg_left (every_code e d) ht.le

theorem alphabet {m : ℕ} :
    Fintype.card (Leaf m) = 2^m ∧ Fintype.card (Node m) + 1 = 2 * 2^m :=
  ⟨Fintype.card_fin _,tree_count m⟩

end Tree
end Separation

#print axioms Separation.Tree.normalized
#print axioms Separation.Tree.contrast
#print axioms Separation.Tree.alphabet
