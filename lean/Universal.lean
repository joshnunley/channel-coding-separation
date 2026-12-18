import Domination

/-! A single mixture, independent of the choice of test or protocol. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem finite_splits (X Y : Type) [Fintype X] [Fintype Y] : Finite (Split X Y) := by
  let Z := Σ k : Fin (width X Y), (Fin (k.val+1) → X) × (Y → Fin (k.val+1)) ×
    (X → Fin (k.val+1)) × (Fin (k.val+1) → Y)
  let mk (z : Z) : Split X Y :=
    ⟨z.1.val,z.1.isLt,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2⟩
  apply Finite.of_surjective mk
  intro r
  exact ⟨⟨⟨r.n,r.small⟩,r.encode,r.decode,r.send,r.read⟩,rfl⟩

theorem finite_adapters (X Y : Type) [Fintype X] [Fintype Y] : Finite (Adapter X Y) := by
  apply Finite.of_surjective (fun z : (X → X) × (Y → Y) => Adapter.mk z.1 z.2)
  intro r
  exact ⟨⟨r.before,r.after⟩,rfl⟩

def credited (W : X → Y → ℝ) (r : Split X Y) := credit W r • clear r

theorem universal_upper [Nonempty X] [Nonempty Y] (W : X → Y → ℝ)
    (hw : ∀ x y, 0 ≤ W x y) :
    ∃ U ∈ convexHull ℝ (Set.range (fun r => factor (width X Y) • credited W r)), W ≤ U := by
  let inst := finite_splits X Y
  apply dominate
  intro F hf
  obtain ⟨r,hr⟩ := one_upper W F hw hf
  refine ⟨r, ?_⟩
  rwa [pair_scale,credited,pair_scale]

theorem universal_lower (W : X → Y → ℝ) (hw : ∀ x y, 0 ≤ W x y) (r : Split X Y) :
    ∃ U ∈ convexHull ℝ (Set.range (useChannel W)), credited W r ≤ U := by
  let inst := finite_adapters X Y
  apply dominate
  intro F hf
  rw [credited,pair_scale]
  exact one_lower W F r hw hf

end Separation

#print axioms Separation.finite_splits
#print axioms Separation.finite_adapters
#print axioms Separation.universal_upper
#print axioms Separation.universal_lower
