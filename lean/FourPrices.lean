import Uniform
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

/-! A short certificate for every uniform test in the four-message
illustration. One vector of prices certifies the intermediate slope. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Four

variable {X Y : Type} [Fintype Y] {k : ℕ}


def target (k : ℕ) : ℝ := if k ≤ 1 then 1 else min (1+k/4) (2:ℝ)

def lower (W : X → Y → ℝ) (k : ℕ) (a : ℝ) :=
  ∃ (e : Fin k → X) (d : Y → Fin k), a ≤ code W e d

theorem extend {W : X → Y → ℝ} {a : ℝ} (h : lower W 4 a) (hk : 4 ≤ k) : lower W k a := by
  obtain ⟨e,d,h⟩ := h
  let i : Fin 4 → Fin k := Fin.castLE hk
  have hi : Function.Injective i := fun u v h => Fin.ext (congrArg (@Fin.val k) h)
  refine ⟨e ∘ Function.invFun i,i ∘ d,?_⟩
  have ht (x : Fin 4) := Function.leftInverse_invFun hi x
  simpa [code,ht] using h

theorem envelope (W : X → Y → ℝ) (p : Y → ℝ) (c : ℝ)
    (h : ∀ x, ∑ y, max (W x y-p y) 0 ≤ c) (e : Fin k → X) (d : Y → Fin k) :
    code W e d ≤ (∑ y, p y) + k * c := by
  calc
    _ ≤ ∑ y, (p y + ∑ i, max (W (e i) y-p y) 0) := by
      refine sum_le_sum fun y _ => ?_
      have hs := single_le_sum (f := fun i => max (W (e i) y-p y) 0)
        (fun i _ => le_max_right _ _) (mem_univ (d y))
      linarith [le_max_left (W (e (d y)) y-p y) 0]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (t := (univ : Finset (Fin k)))]
      exact add_le_add le_rfl (by simpa using sum_le_sum (s := univ) (fun i _ => h (e i)))

structure Certificate (W : X → Y → ℝ) (p t : Y → ℝ) : Prop where
  ok : valid W
  budget : ∑ y, p y = 1
  excess : ∀ x, ∑ y, max (W x y - p y) 0 ≤ (1/4:ℝ)
  total : ∑ y, t y = 2
  caps : ∀ x y, W x y ≤ t y
  two : lower W 2 (3/2)
  three : lower W 3 (7/4)
  four : lower W 4 2

variable {W : X → Y → ℝ} {p t : Y → ℝ}

theorem certified (h : Certificate W p t) (hk : 0 < k) : Best W k (target k) := by
  by_cases he : k ≤ 1
  · have he' : k = 1 := by omega
    subst k
    obtain ⟨f,_,_⟩ := h.four
    have hh (e : Fin 1 → X) (d : Y → Fin 1) : code W e d = target 1 := by
      have hd (y : Y) : d y = 0 := Subsingleton.elim _ _
      simp [code,hd,target,h.ok.2]
    exact ⟨fun e d => (hh e d).le,fun _ => f 0,fun _ => 0,(hh _ _).ge⟩
  constructor
  · intro e d
    have ht := envelope W p (1/4) h.excess e d
    rw [h.budget] at ht
    rw [target,if_neg he]
    exact le_min (by linarith)
      ((sum_le_sum fun y _ => h.caps (e (d y)) y).trans_eq h.total)
  by_cases h4 : 4 ≤ k
  · have ht : target k = 2 := by
      rw [target,if_neg he,min_eq_right]
      linarith [show (4:ℝ) ≤ k by exact_mod_cast h4]
    rw [ht]
    exact extend h.four h4
  rcases (show k = 2 ∨ k = 3 by omega) with rfl|rfl
  · rw [show target 2 = 3/2 by norm_num [target]]
    exact h.two
  rw [show target 3 = 7/4 by norm_num [target]]
  exact h.three

end Four
end Separation

#print axioms Separation.Four.certified
