import Network
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory

/-! Passing from separate nonnegative tests to one convex mixture
    that dominates the target entry by entry. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

def cell (i : X) (j : Y) : X → Y → ℝ :=
  fun x y => if x = i ∧ y = j then 1 else 0

theorem expansion (W : X → Y → ℝ) : (∑ x, ∑ y, W x y • cell x y) = W := by
  funext i j
  simp [Finset.sum_apply,cell,ite_and,sum_ite_irrel]

def payoff (f : (X → Y → ℝ) →L[ℝ] ℝ) (y : Y) (x : X) := f (cell x y)

theorem pairing (W : X → Y → ℝ) (f : (X → Y → ℝ) →L[ℝ] ℝ) :
    pair W (payoff f) = f W := by
  have hh := congrArg f (expansion W)
  simpa only [map_sum,map_smul,smul_eq_mul,payoff,pair] using hh

omit [Fintype X] [Fintype Y] in
theorem nonneg_payoff {W : X → Y → ℝ} {f : (X → Y → ℝ) →L[ℝ] ℝ} {v : ℝ}
    (h : ∀ A ∈ Set.Ici W, v < f A) (y : Y) (x : X) : 0 ≤ payoff f y x := by
  by_contra! bad
  have hw := h W Set.self_mem_Ici
  let t := (f W - v) / (-payoff f y x)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hw.le) (neg_nonneg.mpr bad.le)
  have hh : 0 ≤ cell x y := by
    intro i j
    change (0:ℝ) ≤ _
    unfold cell
    split <;> simp
  have he := h (W + t • cell x y) (le_add_of_nonneg_right (smul_nonneg ht hh))
  rw [map_add,map_smul,smul_eq_mul] at he
  have hx : t * (-payoff f y x) = f W - v := div_mul_cancel₀ _ (neg_pos.mpr bad).ne'
  unfold payoff at hx
  linarith

theorem dominate {Z : Type} [Finite Z] (W : X → Y → ℝ) (U : Z → X → Y → ℝ)
    (test : ∀ F : Y → X → ℝ, (∀ y x, 0 ≤ F y x) → ∃ z, pair W F ≤ pair (U z) F) :
    ∃ A ∈ convexHull ℝ (Set.range U), W ≤ A := by
  suffices hh : ¬Disjoint (convexHull ℝ (Set.range U)) (Set.Ici W) from
    Set.not_disjoint_iff.mp hh
  intro h
  obtain ⟨f,u,v,ha,hu,hb⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull _ _) ((Set.finite_range U).isCompact_convexHull ℝ)
    (convex_Ici W) isClosed_Ici h
  obtain ⟨z,hz⟩ := test (payoff f) (nonneg_payoff hb)
  rw [pairing,pairing] at hz
  exact (not_lt_of_ge hz) ((ha _ (subset_convexHull ℝ _ ⟨z,rfl⟩)).trans
    (hu.trans (hb _ Set.self_mem_Ici)))

theorem pair_scale (W : X → Y → ℝ) (F : Y → X → ℝ) (c : ℝ) :
    pair (c • W) F = c * pair W F := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

end Separation

#print axioms Separation.expansion
#print axioms Separation.pairing
#print axioms Separation.nonneg_payoff
#print axioms Separation.dominate
#print axioms Separation.pair_scale
