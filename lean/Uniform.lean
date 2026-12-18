import TreeProfile

/-! Operational comparison using all uniform message sizes and all adapters. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {X Y U Z : Type} [Fintype Y] [Fintype X] [Fintype Z]

def valid (W : X → Y → ℝ) := (∀ x y, 0 ≤ W x y) ∧ (∀ x, ∑ y, W x y = 1)

def code {k : ℕ} (W : X → Y → ℝ) (e : Fin k → X) (d : Y → Fin k) :=
  ∑ y, W (e (d y)) y

def Best (W : X → Y → ℝ) (k : ℕ) (s : ℝ) :=
  (∀ (e : Fin k → X) (d : Y → Fin k), code W e d ≤ s) ∧
  (∃ (e : Fin k → X) (d : Y → Fin k), s ≤ code W e d)

def Dominates (V : U → Z → ℝ) (W : X → Y → ℝ) :=
  ∀ (k : ℕ) (_ : 0 < k) (e : Fin k → X) (d : Y → Fin k),
    ∃ (e' : Fin k → U) (d' : Z → Fin k), code W e d ≤ code V e' d'

def same (W : X → Y → ℝ) (V : U → Z → ℝ) :=
  Dominates W V ∧ Dominates V W

def run (V : U → Z → ℝ) (F : Y → X → ℝ) (e : X → U) (d : Z → Y) :=
  ∑ x, ∑ z, V (e x) z * F (d z) x

omit [Fintype X] in
theorem code_mean {k : ℕ} (W : X → Y → ℝ) (e : Fin k → X) (d : Y → Fin k) :
    code W e d = ∑ i, ∑ y, if d y = i then W (e i) y else 0 := by
  rw [sum_comm]
  simp [code]

omit [Fintype X] in
theorem same_of_best (W : X → Y → ℝ) (V : U → Z → ℝ)
    (h : ∀ k, 0 < k → ∃ s, Best W k s ∧ Best V k s) : same W V := by
  constructor <;> intro k hk e d
  · obtain ⟨_,⟨_,e',d',h'⟩,hu,_⟩ := h k hk
    exact ⟨e',d',(hu e d).trans h'⟩
  · obtain ⟨_,⟨hu,_⟩,_,e',d',h'⟩ := h k hk
    exact ⟨e',d',(hu e d).trans h'⟩

theorem count_le {k l : ℕ} (e : Fin k → Fin l) (d : Fin l → Fin k) :
    (∑ y, if e (d y) = y then (1:ℝ) else 0) ≤ (min k l : ℕ) := by
  let s := univ.filter (fun y => e (d y) = y)
  have hs : s.card ≤ k := by
    have hin : Set.InjOn d (↑s) := by
      intro y hy z hz he
      exact (mem_filter.mp hy).2.symm.trans ((congrArg e he).trans (mem_filter.mp hz).2)
    simpa using card_le_card_of_injOn d (fun a (_ : a ∈ s) => mem_univ _) hin
  have ht : s.card ≤ l := by simpa using s.card_le_univ
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (le_min hs ht)

theorem count_ge {k l : ℕ} (e : Fin k → Fin l) (d : Fin l → Fin k)
    (ha : ∀ y : Fin l, y.val < k → e (d y) = y) :
    ((min k l : ℕ) : ℝ) ≤ ∑ y, if e (d y) = y then (1:ℝ) else 0 := by
  have he : min k l ≤ (univ.filter (fun y => e (d y) = y)).card := by
    let f := Fin.castLE (min_le_right k l)
    have hin : Set.InjOn f (↑(univ : Finset (Fin (min k l)))) :=
      fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val l) h)
    have hm (i : Fin (min k l)) (_ : i ∈ univ) :
        f i ∈ univ.filter (fun y => e (d y) = y) :=
      mem_filter.mpr ⟨mem_univ _,ha _ (lt_of_lt_of_le i.isLt (min_le_left k l))⟩
    simpa using card_le_card_of_injOn f hm hin
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr he

end Tree
end Separation

#print axioms Separation.Tree.code_mean
#print axioms Separation.Tree.same_of_best
#print axioms Separation.Tree.count_le
#print axioms Separation.Tree.count_ge
