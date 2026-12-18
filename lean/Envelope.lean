import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Greedy selection of rows. At each step maximize the sum of uncovered entries. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

def mass (W : X → Y → ℝ) (g : Y → ℝ) (x : X) : ℝ :=
  ∑ y, max (W x y - g y) 0

variable [Nonempty X] (W : X → Y → ℝ)

theorem best_exists (g : Y → ℝ) : ∃ x, ∀ z, mass W g z ≤ mass W g x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ (mass W g) univ_nonempty
  exact ⟨x,fun z => hx z (mem_univ _)⟩

def best (g : Y → ℝ) := Classical.choose (best_exists W g)

def cover : ℕ → Y → ℝ
  | 0 => fun _ => 0
  | n+1 => fun y => max (cover n y) (W (best W (cover n)) y)

def pick (n : ℕ) := best W (cover W n)

def rest (n : ℕ) (x : X) (y : Y) := max (W x y - cover W n y) 0

def score (n : ℕ) := ∑ y, cover W n y

def gain (n : ℕ) := ∑ y, rest W n (pick W n) y

theorem dominates (n : ℕ) (x : X) : (∑ y, rest W n x y) ≤ gain W n :=
  Classical.choose_spec (best_exists W (cover W n)) x

theorem cover_step (n : ℕ) (y : Y) :
    cover W (n+1) y = cover W n y + rest W n (pick W n) y := by
  rw [cover, rest, pick]
  dsimp only
  rcases le_total (cover W n y) (W (best W (cover W n)) y) with h|h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h), add_sub_cancel]
  · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h),add_zero]

theorem score_step (n : ℕ) : score W (n+1) = score W n + gain W n := by
  simp only [score,cover_step,sum_add_distrib,gain]

theorem gain_pos (n : ℕ) : 0 ≤ gain W n :=
  sum_nonneg fun _ _ => le_max_right _ _

theorem cover_mono {n m : ℕ} (hn : n ≤ m) (y : Y) : cover W n y ≤ cover W m y := by
  induction m,hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => rw [cover]; exact ih.trans (le_max_left _ _)

theorem rest_mono {n m : ℕ} (hn : n ≤ m) (x : X) (y : Y) :
    rest W m x y ≤ rest W n x y :=
  max_le_max (sub_le_sub_left (cover_mono W hn y) _) le_rfl

theorem decreasing (n : ℕ) : gain W (n+1) ≤ gain W n :=
  (sum_le_sum fun y _ => rest_mono W (Nat.le_succ n) (pick W (n+1)) y).trans
    (dominates W n _)

theorem gain_bound (n : ℕ) : ((n:ℝ)+1) * gain W n ≤ score W (n+1) := by
  induction n with
  | zero => rw [score_step]; simp [score,cover]
  | succ n ih =>
    rw [score_step, Nat.cast_succ, add_mul,one_mul]
    exact add_le_add (le_trans (mul_le_mul_of_nonneg_left (decreasing W n)
      (by positivity : 0 ≤ (n:ℝ)+1)) ih) le_rfl

end Separation

#print axioms Separation.best_exists
#print axioms Separation.dominates
#print axioms Separation.cover_step
#print axioms Separation.score_step
#print axioms Separation.gain_pos
#print axioms Separation.cover_mono
#print axioms Separation.rest_mono
#print axioms Separation.decreasing
#print axioms Separation.gain_bound
