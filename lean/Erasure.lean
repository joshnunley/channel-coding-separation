import Price

/-! The array is substochastic in both directions. An erasure symbol
    makes the channel stochastic. The erasure earns zero in the task. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}

def channel (A : Family n) (x : Side n) : Option (Side n) → ℝ
  | some y => entry A x y
  | none => 1 - ∑ y, entry A x y

def task (A : Family n) : Option (Side n) → Side n → ℝ
  | some y => fun x => entry A x y
  | none => fun _ => 0

theorem row_amount (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (x : Side n) :
    (∑ y, entry A x y) ≤ 1 := by
  obtain ⟨j,x⟩ := x
  have hp : 0 < n := by linarith
  let a := point (start n) (1/n) j
  have hx : 0 < a := exp_pos _
  have hq : a^2 = K n j := rfl
  have hu : 2 ≤ a := by
    nlinarith [K_min hp j]
  have hc : 1+1/n ≤ a := by linarith [inverse_lt hn]
  have hh : Graph.hit (K n j) 1 ≤ 1 / (K n j) := by
    rw [Graph.hit,Nat.cast_one,neg_div]
    linarith [add_one_le_exp (-(1 / K n j))]
  have he := row_eval A j x id rfl
  simp only [id_eq] at he
  rw [he]
  apply (mul_le_mul_of_nonneg_left ((ha j).2.1 {x}) (amount_pos hn j).le).trans
  rw [card_singleton, ← mul_assoc, mul_left_comm (amount n j), amount_scale hn]
  apply (mul_le_mul_of_nonneg_left hh (mul_nonneg (by positivity) hx.le)).trans
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (K_pos hp _),one_mul]
  exact (mul_le_mul_of_nonneg_right hc hx.le).trans (by rw [← sq,hq])

theorem channel_nn (hn : 128 ≤ n) {A : Family n} (ha : Valid A)
    (x : Side n) (y : Option (Side n)) : 0 ≤ channel A x y := by
  cases y with
  | some y => exact entry_pos hn _ _ _
  | none => exact sub_nonneg.mpr (row_amount hn ha x)

theorem channel_sum (A : Family n) (x : Side n) : (∑ y, channel A x y) = 1 := by
  rw [Fintype.sum_option]
  exact sub_add_cancel _ _

theorem erasure_le (hn : 128 ≤ n) (A : Family n) (x : Side n) : channel A x none ≤ 1 :=
  sub_le_self _ (sum_nonneg fun y _ => entry_pos hn A x y)

theorem task_nn (hn : 128 ≤ n) (A : Family n) (y : Option (Side n))
    (x : Side n) : 0 ≤ task A y x := by
  cases y with
  | some y => exact entry_pos hn _ _ _
  | none => exact le_rfl

theorem column (hn : 128 ≤ n) {A : Family n} (ha : Valid A)
    (y : Option (Side n)) : (∑ x, task A y x) ≤ 1 := by
  cases y with
  | none => simp [task]
  | some y =>
    have hh := row_amount hn (valid_flip ha) y
    simpa only [task,entry_swap] using hh

end Blocks
end Separation

#print axioms Separation.Blocks.row_amount
#print axioms Separation.Blocks.channel_nn
#print axioms Separation.Blocks.channel_sum
#print axioms Separation.Blocks.erasure_le
#print axioms Separation.Blocks.task_nn
#print axioms Separation.Blocks.column
