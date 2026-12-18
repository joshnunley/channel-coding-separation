import Universal
import Histories

/-! Maximize over a finite nonempty family of protocols closed under local adapters. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {I S : Type} {X Y : I → Type}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [Fintype I]

def Closed (G : S → Kernels X Y → ℝ) :=
  ∀ (s : S) (d : ∀ i, Adapter (X i) (Y i)), ∃ t, ∀ W : Kernels X Y,
    G s (fun i => useChannel (W i) (d i)) = G t W

def Maxima (G : S → Kernels X Y → ℝ) (W : Kernels X Y) (P B : ℝ) :=
  (∃ s, G s W = P) ∧ (∀ s, G s W ≤ P) ∧
  (∃ s r, value (G s) W r = B) ∧ (∀ s r, value (G s) W r ≤ B)

variable [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)]

theorem maxima [Nonempty S] [Fintype S] (G : S → Kernels X Y → ℝ) (W : Kernels X Y) :
    ∃ P B, Maxima G W P B := by
  let spl : ∀ i, Fintype (Split (X i) (Y i)) := fun i => @Fintype.ofFinite _ (finite_splits _ _)
  let inst : ∀ i, Nonempty (Split (X i) (Y i)) := fun i =>
    ⟨⟨0,width_pos _ _,fun _ => Classical.arbitrary _,fun _ => 0,
      fun _ => 0,fun _ => Classical.arbitrary _⟩⟩
  obtain ⟨s,_,hs⟩ := exists_max_image univ (fun j => G j W) univ_nonempty
  obtain ⟨⟨t,r⟩,_,ht⟩ := exists_max_image univ
    (fun j : S × Plan X Y => value (G j.1) W j.2) univ_nonempty
  exact ⟨G s W,value (G t) W r,⟨s,rfl⟩,fun i => hs i (mem_univ _),⟨t,r,rfl⟩,
    fun i q => ht (i,q) (mem_univ _)⟩

theorem separation {G : S → Kernels X Y → ℝ} {W : Kernels X Y} {P B : ℝ}
    (hg : ∀ s, Positive (G s)) (hc : Closed G) (hw : NN W) (hm : Maxima G W P B) :
    B ≤ P ∧ P ≤ overhead X Y * B := by
  obtain ⟨⟨s,hs⟩,hp,⟨t,r,ht⟩,hb⟩ := hm
  constructor
  · obtain ⟨d,hd⟩ := lower W hw (hg t) r
    obtain ⟨u,hu⟩ := hc t d
    rw [hu,ht] at hd
    exact hd.trans (hp u)
  · obtain ⟨q,hq⟩ := upper W hw (hg s)
    rw [hs] at hq
    exact hq.trans (mul_le_mul_of_nonneg_left (hb s q) (prod_nonneg fun _ _ => factor_pos _))

end Separation

#print axioms Separation.maxima
#print axioms Separation.separation
