import FiberSum

/-! A product along a causal transcript is a probability law. Erasing
the final active dependence leaves a normalized row in that fiber. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]

variable {g : Task I Ω A}
variable [Fintype I] [∀ i, Fintype (Y i)]

variable (p : Policy g X Y) (W : Kernels X Y) (ω : Ω)
variable (a : ∀ i, X i)

def query (s : Finset I) (b : ∀ i, Y i) (j : I) :=
  if j ∈ s then p.val.1 ω b j else a j

def partialPath (s : Finset I) (b : ∀ i, Y i) :=
  ∏ j, W j (query p ω a s b j) (b j)

variable (hw : ∀ i x, ∑ y, W i x y = 1)

include hw in
theorem fiber_mass (i : I) (s : Finset I) (hs : ∀ j ∈ s, j ≤ i)
    (b : ∀ j, Y j) :
    (∑ z, partialPath p W ω a s (update b i z)) =
    ∏ j ∈ univ.erase i, W j (query p ω a s b j) (b j) := by
  have he (z : Y i) (j : I) :
      query p ω a s (update b i z) j = query p ω a s b j := by
    unfold query
    split
    · exact past p ω b (hs _ ‹_›) z
    rfl
  have hf (z : Y i) : partialPath p W ω a s (update b i z) =
      W i (query p ω a s b i) z * ∏ j ∈ univ.erase i, W j (query p ω a s b j) (b j) := by
    rw [partialPath,← mul_prod_erase _ _ (mem_univ i),he,update_self]
    congr 1
    refine prod_congr rfl fun j hj => ?_
    rw [he,update_of_ne (mem_erase.mp hj).1]
  simp_rw [hf]
  rw [← sum_mul,hw,one_mul]

variable [∀ i, Nonempty (Y i)]
include hw in
theorem partial_mass (s : Finset I) : (∑ b, partialPath p W ω a s b) = 1 := by
  induction s using Finset.induction_on_max with
  | empty =>
    simp only [partialPath,query,notMem_empty,if_false]
    rw [← Fintype.prod_sum]
    simp [hw]
  | insert i s h ih =>
    apply Eq.trans _ ih
    apply fibers i
    intro b
    have hs : ∀ j ∈ insert i s, j ≤ i := by
      intro j hj
      rcases mem_insert.mp hj with rfl|he
      · exact le_rfl
      exact (h _ he).le
    rw [fiber_mass p W ω a hw i _ hs,fiber_mass p W ω a hw i _ (fun j hj => (h j hj).le)]
    refine prod_congr rfl fun j hj => ?_
    simp [query,(mem_erase.mp hj).1]

include hw in
theorem path_mass [∀ i, Nonempty (X i)] : ∑ b, path p W ω b = 1 := by
  simpa [partialPath,query,path] using
    partial_mass p W ω (fun i => Classical.arbitrary (X i)) hw univ

include hw in
theorem normalized_paths [Fintype Ω] [∀ i, Nonempty (X i)] (hg : ∑ u, g.law u = 1) :
    (∑ u, ∑ b, g.law u * path p W u b) = 1 := by
  simp_rw [← mul_sum,fun u => path_mass p W u hw,mul_one]
  exact hg

end Causal
end Separation

#print axioms Separation.Causal.path_mass
#print axioms Separation.Causal.normalized_paths
