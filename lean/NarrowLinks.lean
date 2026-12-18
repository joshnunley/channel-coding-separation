import HistoryLaw

/-! Interpret the abstract clear channel as a genuine link with
k symbols. In either direction local policies suffice. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]

variable {g : Task I Ω A}
variable [Fintype I] [Fintype Ω] [∀ i, Fintype (Y i)]

variable [∀ i, Fintype (X i)]

abbrev Labels (n : I → ℕ) (i : I) := Fin (n i + 1)

def pureLink (n : I → ℕ) : Kernels (Labels n) (Labels n) :=
  fun _ a b => if a = b then 1 else 0

abbrev lengthOf (r : Plan X Y) := fun i => (r i).n

def compress (p : Policy g X Y) (r : Plan X Y) :
    Policy g (Labels (lengthOf r)) (Labels (lengthOf r)) :=
  wrap p (fun i => (r i).send) (fun i => (r i).read)

theorem compress_score (p : Policy g X Y) (r : Plan X Y) :
    score (compress p r) (pureLink (lengthOf r)) = score p (fun i => clear (r i)) := by
  rw [compress,← rewire]
  congr 1
  funext i x y
  rw [through,sum_eq_single ((r i).send x)]
  · simp [pureLink,clear]
  · intro z _ hz
    simp [pureLink,Ne.symm hz]
  simp

def admissible (X Y : I → Type) [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (n : I → ℕ) := ∀ i, n i < width (X i) (Y i)

variable {n : I → ℕ}

omit [Fintype I] [LinearOrder I] in
theorem rails (h : admissible X Y n) :
    Nonempty (∀ i, Labels n i ↪ X i) ∧ Nonempty (∀ i, Labels n i ↪ Y i) := by
  have hx (i : I) : Nonempty (Labels n i ↪ X i) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact (lt_min_iff.mp (h i)).1)
  have hy (i : I) : Nonempty (Labels n i ↪ Y i) :=
    Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact (lt_min_iff.mp (h i)).2)
  exact ⟨⟨fun i => Classical.choice (hx i)⟩,⟨fun i => Classical.choice (hy i)⟩⟩

def liftPlan (h : admissible X Y n)
    (u : ∀ i, Labels n i ↪ X i) (v : ∀ i, Labels n i ↪ Y i)
    (e : ∀ i, Labels n i → X i) (d : ∀ i, Y i → Labels n i) : Plan X Y :=
  fun i => ⟨n i,h i,e i,d i,invFun (u i),v i⟩

theorem lift_score (p : Policy g (Labels n) (Labels n)) (h : admissible X Y n)
    (u : ∀ i, Labels n i ↪ X i) (v : ∀ i, Labels n i ↪ Y i)
    (e : ∀ i, Labels n i → X i) (d : ∀ i, Y i → Labels n i) :
    score (wrap p (fun i => u i) (fun i => invFun (v i)))
      (fun i => clear (liftPlan h u v e d i)) = score p (pureLink n) := by
  rw [← rewire]
  congr 1
  funext i a b
  have hr := leftInverse_invFun (u i).injective a
  have ht := leftInverse_invFun (v i).injective a
  rw [through,sum_eq_single (v i a)]
  · simp [clear,liftPlan,pureLink,hr,ht]
  · intro z _ hz
    simp [clear,liftPlan,hr,Ne.symm hz]
  simp

end Causal
end Separation

#print axioms Separation.Causal.compress_score
#print axioms Separation.Causal.lift_score
