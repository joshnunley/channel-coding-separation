import Envelope

/-! The step in which both arrays lose some mass. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

def pair (W : X → Y → ℝ) (F : Y → X → ℝ) := ∑ x, ∑ y, W x y * F y x

theorem swap (W : X → Y → ℝ) (F : Y → X → ℝ) : pair W F = pair F W := by
  unfold pair
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

variable [Nonempty X] [Nonempty Y] (W : X → Y → ℝ) (F : Y → X → ℝ)

omit [Nonempty Y] in
theorem peeled (n : ℕ) (x : X) (y : Y) :
    rest W n x y ≤ rest W (n+1) x y + rest W n (pick W n) y := by
  have hp : 0 ≤ rest W n (pick W n) y := le_max_right _ _
  have hh : W x y - cover W (n+1) y ≤ rest W (n+1) x y := le_max_left _ _
  rw [cover_step] at hh
  exact max_le (by linarith) (add_nonneg (le_max_right _ _) hp)

theorem charge (n m : ℕ) (hm : n ≤ m) :
    pair (rest W n) (rest F m) ≤ pair (rest W (n+1)) (rest F m) + gain W n * gain F n := by
  calc
    _ ≤ pair (rest W (n+1)) (rest F m) +
        ∑ x, ∑ y, rest W n (pick W n) y * rest F m y x := by
      unfold pair
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← sum_add_distrib]
      refine sum_le_sum fun y _ => ?_
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (peeled W n x y) (le_max_right _ _)
    _ ≤ _ := by
      apply add_le_add le_rfl
      rw [sum_comm, gain, sum_mul]
      refine sum_le_sum fun y _ => ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_le_sum (fun x _ => rest_mono F hm y x)).trans (dominates F n y))
        (le_max_right _ _)

theorem together (n : ℕ) :
    pair (rest W n) (rest F n) ≤
      pair (rest W (n+1)) (rest F (n+1)) + 2 * (gain W n * gain F n) := by
  have hh := charge F W n (n+1) (Nat.le_succ n)
  rw [swap,swap (rest F (n+1))] at hh
  linarith [charge W F n n le_rfl]

theorem telescope (n : ℕ) : pair (rest W 0) (rest F 0) ≤
    pair (rest W n) (rest F n) + 2 * ∑ i ∈ range n, gain W i * gain F i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ]; linarith [together W F n]

end Separation

#print axioms Separation.swap
#print axioms Separation.peeled
#print axioms Separation.charge
#print axioms Separation.together
#print axioms Separation.telescope
