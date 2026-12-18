import SubsetProfile
import Mathlib.Logic.Equiv.Fintype

/-! Relabel a list and its distinguished member together. The reporting
rule is invariant. The sender and receiver of a competing channel may
absorb any relabelling into their two maps. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ}
abbrev Names (N : ℕ) := Equiv.Perm (Fin N)

theorem move_mark {s t : Book N} {x y : Fin N} (hx : x ∈ s) (hy : y ∈ t)
    (h : s.card = t.card) : ∃ σ : Names N, σ.finsetCongr s = t ∧ σ x = y := by
  let e := s.equivOfCardEq h
  let g := e.trans (Equiv.swap (e ⟨x,hx⟩) ⟨y,hy⟩)
  let σ : Names N := Equiv.extendSubtype (p := fun z => z ∈ s) (q := fun z => z ∈ t) g
  have hs (z : Fin N) (hz : z ∈ s) : σ z = (g ⟨z,hz⟩).val :=
    Equiv.extendSubtype_apply_of_mem (p := fun v => v ∈ s) (q := fun v => v ∈ t) g z hz
  refine ⟨σ,?_,?_⟩
  · rw [Equiv.finsetCongr_apply]
    apply eq_of_subset_of_card_le _ (by rw [card_map,h])
    intro a ha
    obtain ⟨z,hz,rfl⟩ := mem_map.mp ha
    change σ z ∈ t
    rw [hs _ hz]
    exact (g ⟨z,hz⟩).property
  rw [hs _ hx]
  simp [g]

theorem rename_weight (σ : Names N) (s : Book N) :
    mix (σ.finsetCongr s) = mix s := by
  simp [mix,raw,prob,Equiv.finsetCongr_apply]

theorem rename_report (σ : Names N) (s : Book N) (x : Fin N) :
    report N (σ x) (σ.finsetCongr s) = report N x s := by
  rw [report,report,rename_weight,Equiv.finsetCongr_apply]
  exact if_congr (mem_map' σ.toEmbedding) rfl rfl

def permuted (F : Book N → Fin N → ℝ) (σ : Names N) (s : Book N) (x : Fin N) :=
  F (σ.finsetCongr s) (σ x)

theorem preserved (F : Book N → Fin N → ℝ) (σ : Names N) :
    pair (report N) (permuted F σ) = pair (report N) F := by
  unfold pair
  refine Fintype.sum_equiv σ _ _ fun x => Fintype.sum_equiv σ.finsetCongr _ _ fun s => ?_
  rw [rename_report]
  rfl

theorem absorbed {U Z : Type} [Fintype Z] (F : Book N → Fin N → ℝ) (σ : Names N)
    (V : U → Z → ℝ) (e : Fin N → U) (d : Z → Book N) :
    run V (permuted F σ) e d = run V F (e ∘ σ.symm) (σ.finsetCongr ∘ d) := by
  unfold run
  refine Fintype.sum_equiv σ _ _ fun x => ?_
  simp [permuted]

end Lists
end Separation


#print axioms Separation.Lists.move_mark
#print axioms Separation.Lists.preserved
#print axioms Separation.Lists.absorbed
