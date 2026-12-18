import Direct

/-! A finite lower bound for every sufficiently large alphabet budget.
    The payoff is binary and the prior is part of the instance. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation

structure Binary (X Y : Type) [Fintype X] where
  prior : X → ℝ
  nonnegative : ∀ x, 0 ≤ prior x
  mass : ∑ x, prior x = 1
  wins : Y → X → Prop

def table {X Y : Type} [Fintype X] (g : Binary X Y) (y : Y) (x : X) :=
  if g.wins y x then g.prior x else 0

def Attained (N : ℕ) (c : ℝ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y), Nonempty X ∧ Nonempty Y ∧
    width X Y ≤ N ∧ ∃ (W : X → Y → ℝ) (g : Binary X Y),
      (∀ x y, 0 ≤ W x y) ∧ (∀ x, (∑ y, W x y) = 1) ∧ 0 < pair W (table g) ∧
      ∀ r : Split X Y, c * (credit W r * pair (clear r) (table g)) ≤ pair W (table g)

namespace Blocks
variable {n : ℝ}

def normalization (n : ℝ) := ∑ x : Side n, amount n x.1

theorem normalization_pos (hn : 128 ≤ n) : 0 < normalization n := by
  let inst := inhabited hn
  exact sum_pos (fun _ _ => amount_pos hn _) univ_nonempty

def game (hn : 128 ≤ n) (A : Family n) : Binary (Side n) (Option (Side n)) where
  prior x := (normalization n)⁻¹ * amount n x.1
  nonnegative x := mul_nonneg (inv_pos.mpr (normalization_pos hn)).le (amount_pos hn _).le
  mass := by
    rw [← mul_sum]
    exact inv_mul_cancel₀ (normalization_pos hn).ne'
  wins y x := task A y x ≠ 0

theorem game_table (hn : 128 ≤ n) (A : Family n) (x : Side n) (y : Option (Side n)) :
    table (game hn A) y x = (normalization n)⁻¹ * task A y x := by
  by_cases he : task A y x = 0
  · simp [table,game,he]
  · have hx : task A y x = amount n x.1 := by
      cases y with
      | none => exact (he rfl).elim
      | some y =>
        change entry A x y ≠ 0 at he
        change entry A x y = _
        unfold entry at he ⊢
        split at he
        · rename_i h
          rw [dif_pos h]
          split at he
          · exact if_pos ‹_›
          · contradiction
        · contradiction
    rw [table,if_pos (show (game hn A).wins y x from he),hx]
    rfl

theorem normalized_pair (hn : 128 ≤ n) (A : Family n) (U : Side n → Option (Side n) → ℝ) :
    pair U (table (game hn A)) = (normalization n)⁻¹ * pair U (task A) := by
  simp only [pair,game_table,mul_sum,mul_left_comm (normalization n)⁻¹]

theorem attained (hn : 128 ≤ n) {N : ℕ} (hN : exp n ≤ N) : Attained N (target n) := by
  obtain ⟨A,ha⟩ := valid_family hn
  refine ⟨Side n, Option (Side n), inferInstance,inferInstance,inhabited hn,
    ⟨none⟩, (min_le_left _ _).trans (Nat.cast_le.mp ((total hn).trans hN)),
    channel A,game hn A,channel_nn hn ha,channel_sum A,?_,?_⟩
  · rw [normalized_pair]
    exact mul_pos (inv_pos.mpr (normalization_pos hn)) (direct_pos hn ha)
  · intro r
    rw [normalized_pair,normalized_pair,mul_left_comm (credit _ _),
      mul_left_comm (target n)]
    exact mul_le_mul_of_nonneg_left (comparison hn ha r) (inv_pos.mpr (normalization_pos hn)).le

end Blocks

theorem sharpness (N : ℕ) (hN : 128 ≤ log (N:ℝ)) :
    Attained N (log N / 2 - 3 * log (log N) - 8) := by
  have hp : 0 < (N:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _),log_zero] at hN
    norm_num at hN
  exact Blocks.attained hN (exp_log hp).le

end Separation

#print axioms Separation.Blocks.normalization_pos
#print axioms Separation.Blocks.game_table
#print axioms Separation.Blocks.normalized_pair
#print axioms Separation.Blocks.attained
#print axioms Separation.sharpness
