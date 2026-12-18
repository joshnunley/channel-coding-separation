import Network

/-! Nonnegative contractions expressed as sums over complete histories.
    History weights can include both the external law and the payoff. -/

noncomputable section
open scoped Classical
open Finset Function
namespace Separation

variable {I : Type} {X Y : I → Type}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [Fintype I]

variable {L : Type} [Fintype L]

def evaluate (w : L → ℝ) (a : L → ∀ i, X i) (b : L → ∀ i, Y i)
    (W : Kernels X Y) := ∑ l, w l * ∏ i, W i (a l i) (b l i)

theorem evaluate_positive (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (a : L → ∀ i, X i) (b : L → ∀ i, Y i) :
    Positive (evaluate w a b) := by
  intro W hn i
  let c (l : L) := w l * ∏ j ∈ univ.erase i, W j (a l j) (b l j)
  let F (y : Y i) (x : X i) :=
    ∑ l, if x = a l i then (if y = b l i then c l else 0) else 0
  refine ⟨F, ?_, ?_⟩
  · intro y x
    have hp (l : L) : 0 ≤ c l :=
      mul_nonneg (hw l) (prod_nonneg fun j _ => hn j _ _)
    unfold F
    apply sum_nonneg
    intro l _
    split
    · split
      · exact hp l
      · exact le_rfl
    · exact le_rfl
  intro V
  calc
    _ = ∑ l, V (a l i) (b l i) * c l := by
      apply sum_congr rfl
      intro l _
      rw [← mul_prod_erase _ _ (mem_univ i), update_self]
      have he : (∏ j ∈ univ.erase i, update W i V j (a l j) (b l j)) =
          ∏ j ∈ univ.erase i, W j (a l j) (b l j) := by
        refine prod_congr rfl fun j hj => ?_
        simp [(mem_erase.mp hj).1]
      rw [he,mul_left_comm]
    _ = pair V F := by
      unfold pair F
      simp only [mul_sum]
      rw [show (∑ x, ∑ y, ∑ l, V x y *
          (if x = a l i then (if y = b l i then c l else 0) else 0)) =
          ∑ l, ∑ x, ∑ y, V x y *
          (if x = a l i then (if y = b l i then c l else 0) else 0) by
            rw [sum_comm (s := (univ : Finset L))]
            exact sum_congr rfl fun _ _ => sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_eq_single (a l i)]
      · simp [mul_ite]
      · intro x _ hx
        simp [hx]
      · simp

theorem contraction_upper [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]
    (w : L → ℝ) (hw : ∀ l, 0 ≤ w l) (a : L → ∀ i, X i) (b : L → ∀ i, Y i)
    (W : Kernels X Y) (hn : NN W) :
    ∃ r : Plan X Y, evaluate w a b W ≤ overhead X Y * value (evaluate w a b) W r :=
  upper W hn (evaluate_positive w hw a b)

theorem contraction_lower (w : L → ℝ) (hw : ∀ l, 0 ≤ w l)
    (a : L → ∀ i, X i) (b : L → ∀ i, Y i)
    (W : Kernels X Y) (hn : NN W) (r : Plan X Y) :
    ∃ d : ∀ i, Adapter (X i) (Y i),
      value (evaluate w a b) W r ≤ evaluate w a b (fun i => useChannel (W i) (d i)) :=
  lower W hn (evaluate_positive w hw a b) r

end Separation

#print axioms Separation.evaluate_positive
#print axioms Separation.contraction_upper
#print axioms Separation.contraction_lower
