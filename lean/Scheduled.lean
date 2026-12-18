import TeamOptimum

/-! Separation for an actual finite team, with independently chosen
positive link sizes. No closure or multilinearity hypothesis on the
team is required from the caller. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]

variable {g : Task I Ω A}
variable [Fintype I] [Fintype Ω] [∀ i, Fintype (Y i)]

variable [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
variable [Fintype J] [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]

theorem price_bound (p : Policy g X Y) (W : Kernels X Y) (hw : NN W) (r : Plan X Y) :
    value (score p) W r ≤ benchmark g W (lengthOf r) := by
  rw [value,← compress_score,benchmark]
  refine mul_le_mul (prod_le_prod (fun i _ => credit_pos _ (hw i) _) ?_)
    ((optimum_max _ _).2 _) (score_nn _ ?_) ?_
  · intro i _
    exact (uniform_max W (lengthOf r) i).2 (r i).encode (r i).decode
  · intro i x y
    unfold pureLink
    split <;> norm_num
  exact prod_nonneg fun i _ => (credit_pos _ (hw i) (r i)).trans
    ((uniform_max W (lengthOf r) i).2 _ _)

def alternatives (g : Task I Ω A) (W : Kernels X Y) : Set ℝ :=
  {b | ∃ n : I → ℕ, admissible X Y n ∧ benchmark g W n = b}

def separated (g : Task I Ω A) (W : Kernels X Y) := sSup (alternatives g W)

theorem identifies (W : Kernels X Y) (hw : NN W) {P B : ℝ}
    (hm : Maxima (score (g := g)) W P B) :
    P = optimum g W ∧ IsGreatest (alternatives g W) B := by
  obtain ⟨⟨p,hp⟩,hu,⟨q,r,hq⟩,hb⟩ := hm
  have h : ∀ b ∈ alternatives g W, b ≤ B := by
    rintro b ⟨n,hn,rfl⟩
    obtain ⟨p,s,h⟩ := realize g W hn
    exact h ▸ hb p s
  obtain ⟨p₀,h₀⟩ := (optimum_max g W).1
  have hr : admissible X Y (lengthOf r) := fun i => (r i).small
  exact ⟨le_antisymm (hp ▸ (optimum_max g W).2 p) (h₀ ▸ hu p₀),
    ⟨⟨lengthOf r,hr,le_antisymm (h _ ⟨_,hr,rfl⟩) (hq ▸ price_bound q W hw r)⟩,
      fun _ hb' => h _ hb'⟩⟩

variable [∀ i, Nonempty (Y i)]

theorem scheduled (g : Task I Ω A) (W : Kernels X Y) (hw : NN W) :
    IsGreatest (alternatives g W) (separated g W) ∧
    separated g W ≤ optimum g W ∧ optimum g W ≤ overhead X Y * separated g W := by
  let _ : Nonempty (Policy g X Y) := policies
  obtain ⟨P,B,hm⟩ := maxima (score (g := g)) W
  obtain ⟨hp,hb⟩ := identifies W hw hm
  have h := separation positive closed hw hm
  rw [separated,hb.csSup_eq,← hp]
  exact ⟨hb,h⟩

theorem probabilistic (g : Task I Ω A) (W : Kernels X Y)
    (hg : ∑ ω, g.law ω = 1) (hw : ∀ i, Tree.valid (W i)) :
    (∀ p : Policy g X Y, (∑ ω, ∑ b, g.law ω * path p W ω b) = 1) ∧
    IsGreatest (alternatives g W) (separated g W) ∧
    separated g W ≤ optimum g W ∧ optimum g W ≤ overhead X Y * separated g W :=
  ⟨fun p => normalized_paths p W (fun i => (hw i).2) hg,scheduled g W (fun i => (hw i).1)⟩

end Causal
end Separation

#print axioms Separation.Causal.price_bound
#print axioms Separation.Causal.scheduled
#print axioms Separation.Causal.probabilistic
