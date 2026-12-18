import LocalPolicies

/-! Push local maps through the history sum. Raw histories that become
the same visible history must be summed before scoring decisions. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]

variable {g : Task I Ω A}
variable [Fintype I] [Fintype Ω] [∀ i, Fintype (Y i)]


def weight (p : Policy g X Y) (ω : Ω) (b : ∀ i, Y i) :=
  g.law ω * g.pay ω (p.val.2 ω b)

def path (p : Policy g X Y) (W : Kernels X Y) (ω : Ω) (b : ∀ i, Y i) :=
  ∏ i, W i (p.val.1 ω b i) (b i)

def score (p : Policy g X Y) (W : Kernels X Y) :=
  ∑ ω, ∑ b, weight p ω b * path p W ω b

theorem positive [∀ i, Fintype (X i)] (p : Policy g X Y) :
    Positive (score p) := by
  let L := Ω × (∀ i, Y i)
  let w (l : L) := weight p l.1 l.2
  let a (l : L) := p.val.1 l.1 l.2
  let b (l : L) := l.2
  have h : score p = evaluate w a b := by
    funext W
    rw [evaluate,Fintype.sum_prod_type]
    rfl
  rw [h]
  exact evaluate_positive _ (fun _ => mul_nonneg (g.nn _) (g.prize _ _)) _ _

variable [∀ i, Fintype (Z i)]

def through (W : Kernels U Z) (pre : ∀ i, X i → U i) (post : ∀ i, Z i → Y i) :
    Kernels X Y :=
  fun i x y => ∑ z, if post i z = y then W i (pre i x) z else 0

theorem rewire (p : Policy g X Y) (W : Kernels U Z)
    (pre : ∀ i, X i → U i) (post : ∀ i, Z i → Y i) :
    score p (through W pre post) = score (wrap p pre post) W := by
  let virtual (z : ∀ i, Z i) := fun i => post i (z i)
  unfold score
  refine sum_congr rfl fun ω _ => ?_
  unfold path through
  simp only [Fintype.prod_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have he (b : ∀ i, Y i) : (∀ i ∈ (univ : Finset I), post i (z i) = b i) ↔
      virtual z = b := by simp [funext_iff,virtual]
  simp only [prod_ite_zero,he,mul_ite,mul_zero,Fintype.sum_ite_eq]
  rfl

theorem closed [∀ i, Fintype (X i)] : Closed (score (g := g) (X := X) (Y := Y)) := by
  intro p d
  exact ⟨wrap p (fun i => (d i).before) (fun i => (d i).after),
    fun W => rewire p W _ _⟩

end Causal
end Separation

#print axioms Separation.Causal.positive
#print axioms Separation.Causal.rewire
#print axioms Separation.Causal.closed
