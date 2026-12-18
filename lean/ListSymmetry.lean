import MarkedSets

/-! Average the reward over all common permutations without changing
the report value or increasing the best competing score. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ}
variable (F : Book N → Fin N → ℝ)

def averaged (s : Book N) (x : Fin N) :=
  (∑ σ : Names N, permuted F σ s x) / Fintype.card (Names N)

theorem names_pos (N : ℕ) : 0 < (Fintype.card (Names N):ℝ) :=
  Nat.cast_pos.mpr Fintype.card_pos

theorem balanced {s t : Book N} {x y : Fin N} (hx : x ∈ s) (hy : y ∈ t)
    (h : s.card = t.card) : averaged F s x = averaged F t y := by
  obtain ⟨σ,rfl,rfl⟩ := move_mark hx hy h
  unfold averaged
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [permuted,
    Equiv.finsetCongr_apply,map_map]
  rfl

theorem averaged_nn (hf : ∀ s x, 0 ≤ F s x) (s : Book N) (x : Fin N) :
    0 ≤ averaged F s x :=
  div_nonneg (sum_nonneg fun _ _ => hf _ _) (names_pos _).le

theorem averaged_pair :
    pair (report N) (averaged F) = pair (report N) F := by
  have h : (∑ σ : Names N, pair (report N) (permuted F σ)) =
      (Fintype.card (Names N):ℝ) * pair (report N) F := by simp [preserved]
  unfold pair at h
  unfold pair averaged
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [div_eq_iff (names_pos _).ne',mul_comm _ (Fintype.card (Names N) : ℝ),← h]
  rw [sum_comm (s := (univ : Finset (Names N)))]
  exact sum_congr rfl (fun x _ => sum_comm)

theorem averaged_run {U Z : Type} [Fintype Z] (V : U → Z → ℝ) {P : ℝ}
    (h : ∀ e d, run V F e d ≤ P) (e : Fin N → U) (d : Z → Book N) :
    run V (averaged F) e d ≤ P := by
  have hh := sum_le_sum (s := univ) (fun σ : Names N => fun _ =>
    (absorbed F σ V e d).trans_le (h _ _))
  rw [sum_const,card_univ,nsmul_eq_mul] at hh
  unfold run averaged
  simp only [← mul_div_assoc,← sum_div,mul_sum]
  rw [div_le_iff₀ (names_pos _),mul_comm P]
  apply le_trans _ hh
  unfold run
  rw [sum_comm (s := (univ : Finset (Names N)))]
  exact le_of_eq (sum_congr rfl fun x _ => sum_comm)

end Lists
end Separation


#print axioms Separation.Lists.balanced
#print axioms Separation.Lists.averaged_pair
#print axioms Separation.Lists.averaged_run
