import Weights
import EqualCells

/-! A geometric law on resolutions 1, M, ..., M^d. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

structure Setup where
  M : ℕ
  d : ℕ
  r : ℝ
  above : 1 < r
  below : r < M

namespace Setup

variable (s : Setup)

abbrev Level := Fin (s.d+1)
abbrev K (i : ℕ) := s.M^i
def L := s.K s.d
abbrev Letter := Fin s.L
abbrev Reply := Group s.M s.d

def ratio := s.r / s.M
def weight (i : ℕ) := s.ratio^i
def total := ∑ i : s.Level, s.weight i
def law (i : s.Level) := s.weight i / s.total
def profile (k : ℕ) := ∑ i : s.Level, s.law i * (min k (s.K i) : ℕ)

theorem r_pos : 0 < s.r := zero_lt_one.trans s.above
theorem M_pos : 0 < s.M := Nat.cast_pos.mp (s.r_pos.trans s.below)
theorem K_pos (i : ℕ) : 0 < s.K i := pow_pos s.M_pos _
theorem L_pos : 0 < s.L := s.K_pos _
theorem K_le (i : s.Level) : s.K i ≤ s.L :=
  Nat.pow_le_pow_right s.M_pos (Nat.le_of_lt_succ i.isLt)
theorem K_dvd (i : s.Level) : s.K i ∣ s.L :=
  Nat.pow_dvd_pow _ (Nat.le_of_lt_succ i.isLt)

theorem ratio_pos : 0 < s.ratio := div_pos s.r_pos (Nat.cast_pos.mpr s.M_pos)
theorem ratio_lt : s.ratio < 1 := (div_lt_one (Nat.cast_pos.mpr s.M_pos)).mpr s.below
theorem weight_pos (i : ℕ) : 0 < s.weight i := pow_pos s.ratio_pos _
theorem total_pos : 0 < s.total := sum_pos (fun _ _ => s.weight_pos _) univ_nonempty
theorem law_pos (i : s.Level) : 0 < s.law i := div_pos (s.weight_pos _) s.total_pos

theorem law_sum : (∑ i, s.law i) = 1 := by
  simp only [law,div_eq_mul_inv,← sum_mul]
  exact mul_inv_cancel₀ s.total_pos.ne'

theorem mass (i : ℕ) : s.weight i * s.K i = s.r ^ i := by
  rw [weight,K,ratio,Nat.cast_pow,div_pow]
  exact div_mul_cancel₀ _ (pow_pos (Nat.cast_pos.mpr s.M_pos) _).ne'

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.r_pos
#print axioms Separation.Prior.Setup.M_pos
#print axioms Separation.Prior.Setup.K_pos
#print axioms Separation.Prior.Setup.L_pos
#print axioms Separation.Prior.Setup.K_le
#print axioms Separation.Prior.Setup.K_dvd
#print axioms Separation.Prior.Setup.ratio_pos
#print axioms Separation.Prior.Setup.ratio_lt
#print axioms Separation.Prior.Setup.weight_pos
#print axioms Separation.Prior.Setup.total_pos
#print axioms Separation.Prior.Setup.law_pos
#print axioms Separation.Prior.Setup.law_sum
#print axioms Separation.Prior.Setup.mass
