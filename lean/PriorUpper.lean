import Weights

/-! Worst prior-dependent loss given the full uniform profile. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {M d : ℕ} {X Y U Z : Type} [Fintype Y] [Fintype Z]
variable (W : X → Y → ℝ) (V : U → Z → ℝ) (p : Group M d → ℝ)

theorem next_group (hM : 0 < M) (hw : valid W) (hv : valid V) (h : Dominates V W)
    (hp : ∀ i, 0 ≤ p i) (hs : Sorted p) (e : Group M d → X) (g : Y → Group M d)
    {E : Group M d → U} {D : Z → Group M d} (ho : Opt V p E D) (i : Fin d) :
    piece W p e g (here i.succ) ≤
      success V p E D + ((M:ℝ)-1) * piece V p E D (here i.castSucc) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun z => p (mark i.succ z))
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (pow_pos hM _)))
  refine bundle W hw V hv h p hp e g ho (here i.castSucc) (here i.succ)
    (mark i.castSucc) (locate hM i.castSucc) (fun _ => rfl) (mark_id _ _)
    (mark i.succ) (locate hM i.succ) (locate_id _ _) ?_ (hp (mark i.succ j)) ?_
    (pow_pos hM _) (pow_succ' _ _)
  · intro a ha
    simpa only [locate_id hM i.succ a ha] using hj (locate hM i.succ a) (mem_univ _)
  exact fun l => hs _ _ Fin.castSucc_lt_succ

theorem prior_upper [Fintype U] [Nonempty U] (hM : 0 < M) (hw : valid W) (hv : valid V)
    (h : Dominates V W) (hp : ∀ i, 0 ≤ p i) (hs : Sorted p)
    (e : Group M d → X) (g : Y → Group M d) :
    ∃ E D, success W p e g ≤ ((d:ℝ) + M) * success V p E D := by
  let inst : Nonempty (Group M d) := ⟨first M d⟩
  obtain ⟨E,D,ho⟩ := optimum V p
  refine ⟨E,D,?_⟩
  have h0 := (single W hw p hp e g (here 0) (first M d) first_unique).trans
    (one_label V hv p ho (first M d))
  have ht := sum_le_sum (s := univ) (fun i _ => next_group W V p hM hw hv h hp hs e g ho i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at ht
  have he := combined V p E D
  rw [Fin.sum_univ_castSucc] at he
  have hu : (∑ i : Fin d, piece V p E D (here i.castSucc)) ≤ success V p E D :=
    he ▸ le_add_of_nonneg_right (piece_nn V hv p hp E D _)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  rw [← combined W p e g,Fin.sum_univ_succ]
  linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hm)]

end Prior
end Separation

#print axioms Separation.Prior.next_group
#print axioms Separation.Prior.prior_upper
