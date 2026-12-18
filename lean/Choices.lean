import Envelope

/-! Greedy scores come from concrete encoders and decoders.
    After all rows could have been chosen the residual vanishes. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]
variable [Nonempty X] (W : X → Y → ℝ)

theorem realized (hw : ∀ x y, 0 ≤ W x y) (n : ℕ) (y : Y) :
    ∃ i : Fin (n+1), W (pick W i.val) y = cover W (n+1) y := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    rw [cover]
    change W (pick W 0) y = max 0 (W (pick W 0) y)
    exact (max_eq_right (hw _ _)).symm
  | succ n ih =>
    by_cases h : cover W (n+1) y ≤ W (pick W (n+1)) y
    · refine ⟨⟨n+1,by omega⟩,?_⟩
      rw [cover]
      exact (max_eq_right h).symm
    · obtain ⟨i,hi⟩ := ih
      refine ⟨i.castSucc,?_⟩
      rw [cover]
      exact hi.trans (max_eq_left (le_of_not_ge h)).symm

theorem vanished {i n : ℕ} (h : i < n) (y : Y) : rest W n (pick W i) y = 0 := by
  have hc : W (pick W i) y ≤ cover W (i+1) y := by
    rw [cover]
    exact le_max_right _ _
  exact max_eq_right (sub_nonpos.mpr (hc.trans (cover_mono W h y)))

theorem gain_mono {i n : ℕ} (h : i ≤ n) : gain W n ≤ gain W i :=
  (sum_le_sum fun y _ => rest_mono W h (pick W n) y).trans (dominates W i _)

theorem unique_pick {i j : ℕ} (h : i < j) (hj : 0 < gain W j) :
    pick W i ≠ pick W j := by
  intro he
  have hz : gain W j = 0 := by
    rw [gain, ← he]
    exact sum_eq_zero fun y _ => vanished W h y
  exact hj.ne' hz

theorem exhausted {n : ℕ} (hn : Fintype.card X ≤ n) (x : X) (y : Y) :
    rest W n x y = 0 := by
  have hz : gain W n ≤ 0 := by
    by_contra! hp
    have inj : Function.Injective (fun i : Fin (n+1) => pick W i.val) := by
      intro i j he
      rcases lt_trichotomy i.val j.val with h|h|h
      · exact (unique_pick W h (hp.trans_le (gain_mono W (by omega))) he).elim
      · exact Fin.ext h
      · exact (unique_pick W h (hp.trans_le (gain_mono W (by omega))) he.symm).elim
    have hh := Fintype.card_le_of_injective _ inj
    rw [Fintype.card_fin] at hh
    omega
  exact le_antisymm ((single_le_sum (f := rest W n x) (fun _ _ => le_max_right _ _)
    (mem_univ y)).trans ((dominates W n x).trans hz)) (le_max_right _ _)

end Separation

#print axioms Separation.realized
#print axioms Separation.vanished
#print axioms Separation.gain_mono
#print axioms Separation.unique_pick
#print axioms Separation.exhausted
