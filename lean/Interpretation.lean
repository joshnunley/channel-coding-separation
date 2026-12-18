import Link

/-! Row masses and the uniform-label interpretation of a code. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem credit_mean (W : X → Y → ℝ) (r : Split X Y) :
    credit W r =
      (∑ i, ∑ y, if r.decode y = i then W (r.encode i) y else 0) /
        (Fintype.card (Fin (r.n+1)) : ℝ) := by
  rw [sum_comm]
  simp [credit]

theorem credit_le_one (W : X → Y → ℝ) (hw : ∀ x y, 0 ≤ W x y)
    (hs : ∀ x, ∑ y, W x y = 1) (r : Split X Y) :
    credit W r ≤ 1 := by
  rw [credit_mean,div_le_iff₀ (by simp; positivity), one_mul]
  calc
    _ ≤ ∑ i, ∑ y, W (r.encode i) y := by
      refine sum_le_sum fun i _ => sum_le_sum fun y _ => ?_
      split
      · exact le_rfl
      · exact hw _ _
    _ = _ := by simp [hs]

theorem clear_mass (r : Split X Y) (x : X) : ∑ y, clear r x y = 1 := by
  simp [clear]

omit [Fintype X] in
theorem use_mass (W : X → Y → ℝ) (hs : ∀ x, ∑ y, W x y = 1) (d : Adapter X Y) (x : X) :
    ∑ y, useChannel W d x y = 1 := by
  unfold useChannel
  rw [sum_comm]
  simp [hs]

end Separation

#print axioms Separation.credit_mean
#print axioms Separation.credit_le_one
#print axioms Separation.clear_mass
#print axioms Separation.use_mass
