import NarrowLinks
import Uniform

/-! Define the operational values by maxima over the actual local
policies and codes. The empty class is excluded by constant policies. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]


theorem attained {S : Type} [Nonempty S] [Finite S] (f : S → ℝ) :
    (∃ p, f p = sSup (Set.range f)) ∧ ∀ p, f p ≤ sSup (Set.range f) := by
  let _ := Fintype.ofFinite S
  obtain ⟨p,_,hp⟩ := exists_max_image univ f univ_nonempty
  have h : IsGreatest (Set.range f) (f p) := by
    refine ⟨⟨p,rfl⟩,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hp _ (mem_univ _)
  rw [h.csSup_eq]
  exact ⟨⟨p,rfl⟩,fun _ => hp _ (mem_univ _)⟩

variable {g : Task I Ω A}
variable [Fintype I] [Fintype Ω] [∀ i, Fintype (Y i)]


def optimum (g : Task I Ω A) (W : Kernels X Y) :=
  sSup (Set.range (fun p : Policy g X Y => score p W))

theorem score_nn (p : Policy g X Y) {W : Kernels X Y} (h : NN W) : 0 ≤ score p W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (g.nn _) (g.prize _ _)) (prod_nonneg fun _ _ => h _ _ _)

variable [∀ i, Fintype (X i)]

def uniform (W : Kernels X Y) (n : I → ℕ) (i : I) :=
  sSup (Set.range (fun p : (Labels n i → X i) × (Y i → Labels n i) =>
    Tree.code (W i) p.1 p.2 / ((n i:ℝ)+1)))

def benchmark (g : Task I Ω A) (W : Kernels X Y) (n : I → ℕ) :=
  (∏ i, uniform W n i) * optimum g (pureLink n)

variable [∀ i, Nonempty (X i)]

omit [LinearOrder I] [Fintype I] in
theorem uniform_max (W : Kernels X Y) (n : I → ℕ) (i : I) :
    (∃ e d, Tree.code (k := n i + 1) (W i) e d / ((n i:ℝ)+1) = uniform W n i) ∧
    ∀ e d, Tree.code (k := n i + 1) (W i) e d / ((n i:ℝ)+1) ≤ uniform W n i := by
  obtain ⟨⟨⟨e,d⟩,he⟩,h⟩ := attained (fun p : (Labels n i → X i) × (Y i → Labels n i) =>
    Tree.code (W i) p.1 p.2 / ((n i:ℝ)+1))
  exact ⟨⟨e,d,he⟩,fun a b => h (a,b)⟩

variable [Fintype J] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

theorem optimum_max (g : Task I Ω A) (W : Kernels X Y) :
    (∃ p : Policy g X Y, score p W = optimum g W) ∧
    ∀ p : Policy g X Y, score p W ≤ optimum g W := by
  have : Nonempty (Policy g X Y) := policies
  exact attained _

omit [∀ i, Nonempty (X i)] in
theorem realize (g : Task I Ω A) (W : Kernels X Y) {n : I → ℕ} (hn : admissible X Y n) :
    ∃ (p : Policy g X Y) (r : Plan X Y),
      value (score p) W r = benchmark g W n := by
  obtain ⟨⟨u⟩,⟨v⟩⟩ := rails hn
  have : ∀ i, Nonempty (X i) := fun i => ⟨u i 0⟩
  obtain ⟨p,hp⟩ := (optimum_max g (pureLink n)).1
  choose e d he using fun i => (uniform_max W n i).1
  let r := liftPlan hn u v e d
  have hc (i : I) : credit (W i) (r i) = uniform W n i := he i
  refine ⟨wrap p (fun i => u i) (fun i => invFun (v i)),r,?_⟩
  rw [value,benchmark,← hp,← lift_score p hn u v e d]
  simp only [hc,r]

end Causal
end Separation

#print axioms Separation.Causal.optimum_max
#print axioms Separation.Causal.realize
