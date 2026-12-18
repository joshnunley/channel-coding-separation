import Scheduled
import ListUpper

/-! Tensorize a single-use price on all nonnegative matrices across
arbitrary adaptive calls. The input and output alphabets can change. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]

variable {g : Task I Ω A}
variable [Fintype I] [Fintype Ω] [∀ i, Fintype (Y i)]


open Separation.Tree
variable [∀ i, Fintype (X i)] [∀ i, Fintype (U i)] [∀ i, Fintype (Z i)]
variable [∀ i, Nonempty (X i)] [∀ i, Nonempty (U i)] [∀ i, Nonempty (Y i)]
variable [Fintype J] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

def price (W : Kernels X Y) (V : Kernels U Z) (r : I → ℝ) :=
  ∀ i (F : Y i → X i → ℝ), (∀ y x, 0 ≤ F y x) →
    ∃ e d, pair (W i) F ≤ r i * run (V i) F e d

theorem transfer (g : Task I Ω A) (W : Kernels X Y) (V : Kernels U Z) (r : I → ℝ)
    (hw : NN W) (hv : NN V) (hr : ∀ i, 0 ≤ r i) (he : price W V r) :
    optimum g W ≤ (∏ i, r i) * optimum g V := by
  obtain ⟨p,hp⟩ := (optimum_max g W).1
  have step (i : I) (F : Y i → X i → ℝ) (hf : ∀ y x, 0 ≤ F y x) :
      ∃ a : (X i → U i) × (Z i → Y i),
        1 * pair (W i) F ≤ r i * pair (mapEnds (V i) a) F := by
    obtain ⟨e,d,h⟩ := he i F hf
    exact ⟨(e,d),by rw [one_mul,endpoints]; exact h⟩
  have pos (i : I) (a : (X i → U i) × (Z i → Y i)) (x : X i) (y : Y i) :
      0 ≤ mapEnds (V i) a x y := by
    refine sum_nonneg fun z _ => ?_
    split
    · exact hv _ _ _
    exact le_rfl
  obtain ⟨a,ha⟩ := iterate_on W hw (positive p) (fun i => mapEnds (V i)) pos
    (fun _ _ => 1) (fun i _ => r i) (fun _ _ => zero_le_one) (fun i _ => hr i) step univ
  have hh : score p W ≤ (∏ i, r i) *
      score p (through V (fun i => (a i).1) (fun i => (a i).2)) := by
    unfold mix at ha
    simpa using! ha
  rw [hp,rewire] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((optimum_max g V).2 _)
    (prod_nonneg fun i _ => hr i))

theorem across (g : Task I Ω A) (W : Kernels X Y) (V : Kernels U Z)
    (hw : ∀ i, valid (W i)) (hv : ∀ i, valid (V i))
    (hd : ∀ i, Dominates (V i) (W i)) :
    optimum g W ≤ overhead X Y * optimum g V :=
  transfer g W V _ (fun i => (hw i).1) (fun i => (hv i).1)
    (fun _ => factor_pos _) (fun i F => order_upper _ _ F (hw i) (hv i) (hd i))

theorem lists (g : Task I Ω A) (n : I → ℕ) (hn : ∀ i, 0 < n i) (V : Kernels U Z)
    (hv : ∀ i, valid (V i)) (hd : ∀ i, Dominates (V i) (Lists.report (n i))) :
    optimum g (fun i => Lists.report (n i)) ≤
      (∏ i, ((Real.log (n i)/2+2)/√Real.pi + 1)) * optimum g V := by
  have : ∀ i, Nonempty (Fin (n i)) := fun i => ⟨⟨0,hn i⟩⟩
  refine transfer g (fun i => Lists.report (n i)) V _ (fun i => (Lists.report_valid _).1)
    (fun i => (hv i).1) ?_ (fun i F => Lists.converse _ F (hn i) (hv i) (hd i))
  intro i
  have := Real.log_nonneg (show 1 ≤ (n i:ℝ) by exact_mod_cast hn i)
  positivity

end Causal
end Separation

#print axioms Separation.Causal.transfer
#print axioms Separation.Causal.across
#print axioms Separation.Causal.lists
