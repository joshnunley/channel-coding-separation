import Multilinear
import LogFactor

/-! Separate the calls, allowing a different intermediate alphabet at each.
    Lower comparison uses only relabelling codes, upper only greedy choices. -/

noncomputable section
open scoped Classical
open Finset Function
namespace Separation

variable {I : Type} {X Y : I → Type}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
variable [Fintype I]

abbrev Plan (X Y : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] :=
  ∀ i, Split (X i) (Y i)

def value (G : Kernels X Y → ℝ) (W : Kernels X Y) (r : Plan X Y) :=
  (∏ i, credit (W i) (r i)) * G (fun i => clear (r i))

def overhead (X Y : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] :=
  ∏ i, factor (width (X i) (Y i))

theorem overhead_bound [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] :
    overhead X Y ≤ ∏ i, (2 + Real.log (width (X i) (Y i)) / 2) :=
  prod_le_prod (fun _ _ => factor_pos _) (fun i _ => logarithmic _ (width_pos (X i) (Y i)))

theorem lower (W : Kernels X Y) (hw : NN W) {G : Kernels X Y → ℝ} (hg : Positive G)
    (r : Plan X Y) :
    ∃ d : ∀ i, Adapter (X i) (Y i), value G W r ≤ G (fun i => useChannel (W i) (d i)) := by
  let inst : ∀ i, Nonempty (Adapter (X i) (Y i)) := fun _ => ⟨⟨id,id⟩⟩
  have step (i : I) (F : Y i → X i → ℝ) (hf : ∀ y x, 0 ≤ F y x) :
      ∃ d : Adapter (X i) (Y i),
        credit (W i) (r i) * pair (clear (r i)) F ≤ 1 * pair (useChannel (W i) d) F := by
    simpa only [one_mul] using one_lower (W i) F (r i) (hw i) hf
  obtain ⟨d,hd⟩ := iterate_on (fun i => clear (r i)) (fun i => clear_pos (r i)) hg
    (fun i => useChannel (W i)) (fun i => use_pos (W i) (hw i))
    (fun i _ => credit (W i) (r i)) (fun _ _ => 1) (fun i _ => credit_pos _ (hw i) _)
    (fun _ _ => zero_le_one) step univ
  refine ⟨d, ?_⟩
  unfold mix at hd
  simpa [value] using hd

theorem upper [∀ i, Nonempty (X i)] [∀ i, Nonempty (Y i)] (W : Kernels X Y) (hw : NN W)
    {G : Kernels X Y → ℝ} (hg : Positive G) :
    ∃ r : Plan X Y, G W ≤ overhead X Y * value G W r := by
  let inst : ∀ i, Nonempty (Split (X i) (Y i)) := fun i =>
    ⟨⟨0,width_pos _ _,fun _ => Classical.arbitrary _, fun _ => 0,
      fun _ => 0,fun _ => Classical.arbitrary _⟩⟩
  have step (i : I) (F : Y i → X i → ℝ) (hf : ∀ y x, 0 ≤ F y x) :
      ∃ a : Split (X i) (Y i), 1 * pair (W i) F ≤
        factor (width (X i) (Y i)) * credit (W i) a * pair (clear a) F := by
    simpa only [one_mul,mul_assoc] using one_upper (W i) F (hw i) hf
  obtain ⟨r,hr⟩ := iterate_on W hw hg (fun _ a => clear a) (fun _ => clear_pos)
    (fun _ _ => 1) (fun i a => factor (width (X i) (Y i)) * credit (W i) a)
    (fun _ _ => zero_le_one)
    (fun i a => mul_nonneg (factor_pos _) (credit_pos _ (hw i) a)) step univ
  refine ⟨r,?_⟩
  unfold mix at hr
  simpa [overhead,value,prod_mul_distrib,mul_assoc] using hr

end Separation

#print axioms Separation.overhead_bound
#print axioms Separation.lower
#print axioms Separation.upper
