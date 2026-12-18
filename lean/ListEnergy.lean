import SubsetProfile
import Guessing

/-! Reward only a correct inclusion. The budget is per guessed subset,
independently of which channel output suggested it. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


open Prior
variable {N : ℕ}

def size (s : Book N) := (s.card : ℝ) / N

def prize (s : Book N) := √((N:ℝ)/s.card) - 1

def reward (s : Book N) (x : Fin N) := if x ∈ s then prize s else 0

theorem card_le (s : Book N) : s.card ≤ N := by simpa using s.card_le_univ

theorem reward_nn (s : Book N) (x : Fin N) : 0 ≤ reward s x := by
  unfold reward
  split
  · rename_i h
    have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,h⟩)
    exact sub_nonneg.mpr (Real.one_le_sqrt.mpr
      ((one_le_div hp).mpr (Nat.cast_le.mpr (card_le s))))
  exact le_rfl

theorem list_sum (s : Book N) (a : ℝ) :
    (∑ x, if x ∈ s then a else 0) = (s.card:ℝ) * a := by
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]

theorem reward_budget (s : Book N) :
    (∑ x, ((reward s x)^2 + 2 * reward s x)) ≤ (N:ℝ) := by
  have h (x : Fin N) : (reward s x)^2 + 2 * reward s x =
      if x ∈ s then (N:ℝ)/s.card - 1 else 0 := by
    unfold reward prize
    split
    · nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ (N:ℝ)/s.card by positivity)]
    simp
  simp_rw [h]
  rw [list_sum,mul_sub,mul_one]
  by_cases hs : (s.card:ℝ) = 0
  · simp [hs]
  rw [mul_div_cancel₀ _ hs]
  exact sub_le_self _ (by positivity)

theorem list_entry (x : Fin N) (z : Atom N) (c : Cell N) (s : Book N) :
    2 * (weight c z * reward s x) ≤
      hill c z ^ 2 + ((reward s x)^2 + 2 * reward s x) := by
  nlinarith [mul_le_mul_of_nonneg_right (weight_bounds c z).2.2 (reward_nn s x),
    sq_nonneg (hill c z - reward s x)]

theorem list_budget (e : Fin N → Cell N) (d : Atom N → Book N) :
    run (cells N) reward e d ≤ N := by
  have hs := sum_le_sum (s := univ) (fun x _ => sum_le_sum (s := univ)
    (fun z _ => list_entry x z (e x) (d z)))
  simp only [sum_add_distrib,← mul_sum,hill_energy] at hs
  have ht : (∑ x, ∑ z, ((reward (d z) x)^2 + 2 * reward (d z) x)) ≤
      (Nat.factorial N:ℝ) * N := by
    rw [sum_comm]
    simpa [Atom] using sum_le_sum (s := univ) (fun z _ => reward_budget (d z))
  simp only [sum_add_distrib,← mul_sum] at ht
  have he : (Nat.factorial N:ℝ) * run (cells N) reward e d =
      ∑ x, ∑ z, weight (e x) z * reward (d z) x := by
    unfold run cells
    simp_rw [mul_sum,← mul_assoc,mul_div_cancel₀ _ (atom_pos N).ne']
  rw [← he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin] at hs
  apply le_of_mul_le_mul_left _ (atom_pos N)
  linarith

end Lists
end Separation


#print axioms Separation.Lists.reward_budget
#print axioms Separation.Lists.list_budget
