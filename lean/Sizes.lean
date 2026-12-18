import Allocation
import Dense

/-! Explicit dimensions for a family of blocks fitting a prescribed alphabet.
    Here n is the logarithm of the alphabet size. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

def start (n : ℝ) := log (4*n) / 2

def height (n : ℝ) := n - 6 * log n - 10

def count (n : ℝ) := ⌈n * height n / 2⌉₊

def K (n : ℝ) (j : ℕ) := (point (start n) (1/n) j)^2

def size (n : ℝ) (j : ℕ) := ⌈100 * n^4 * K n j⌉₊

variable {n : ℝ}

theorem height_pos (hn : 128 ≤ n) : 0 < height n := by
  have hp : 0 < n := by linarith
  have hh := log_le_sub_one_of_pos (show 0 < n/16 by positivity)
  rw [log_div hp.ne' (by norm_num),show (16:ℝ) = 2^4 by norm_num,log_pow] at hh
  norm_num at hh
  unfold height
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem count_pos (hn : 128 ≤ n) : 0 < count n := by
  have hh := height_pos hn
  have hp : 0 < n := by linarith
  exact Nat.ceil_pos.mpr (by positivity)

theorem K_eq (hp : 0 < n) (j : ℕ) :
    K n j = 4*n * exp (j * (2/n)) := by
  rw [K,point,← exp_nat_mul, start]
  norm_num only [Nat.cast_ofNat]
  rw [show 2 * (log (4*n)/2 + (j:ℝ)*(1/n)) = log (4*n) + j*(2/n) by ring,
    exp_add,exp_log (by positivity)]

theorem K_min (hp : 0 < n) (j : ℕ) : 4*n ≤ K n j := by
  rw [K_eq hp]
  exact le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))

theorem K_pos (hp : 0 < n) (j : ℕ) : 0 < K n j :=
  lt_of_lt_of_le (by positivity) (K_min hp j)

theorem size_lo (n : ℝ) (j : ℕ) : 100*n^4*K n j ≤ (size n j : ℝ) :=
  Nat.le_ceil _

theorem size_pos (hp : 0 < n) (j : ℕ) : 0 < size n j := by
  have hh := K_pos hp j
  exact Nat.ceil_pos.mpr (by positivity)

theorem size_hi (hn : 128 ≤ n) (j : ℕ) :
    (size n j : ℝ) ≤ 101*n^4*K n j := by
  have hp : 0 < n := by linarith
  have hk := K_pos hp j
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100*n^4*K n j)
  have hh : 1 ≤ n^4 * K n j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (by linarith [K_min hp j])
  unfold size
  linarith

theorem size_ge (hn : 128 ≤ n) (j : ℕ) : K n j ≤ (size n j : ℝ) := by
  have hk := K_pos (by linarith : 0 < n) j
  apply le_trans _ (size_lo _ _)
  exact le_mul_of_one_le_left hk.le (by linarith [one_le_pow₀ (n := 4) (by linarith : 1 ≤ n)])

end Blocks
end Separation

#print axioms Separation.Blocks.height_pos
#print axioms Separation.Blocks.count_pos
#print axioms Separation.Blocks.K_eq
#print axioms Separation.Blocks.K_min
#print axioms Separation.Blocks.K_pos
#print axioms Separation.Blocks.size_lo
#print axioms Separation.Blocks.size_pos
#print axioms Separation.Blocks.size_hi
#print axioms Separation.Blocks.size_ge
