import AllSets

/-! A weighted averaging argument supplies the density. No separate
    lower-tail concentration result is needed. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Graph

variable {I : Type} [Fintype I]

def Good (K e : ℝ) (A : Grid I) : Prop :=
  Small K e A ∧ Small K e (tr A) ∧ (1-e) / K * scale I ^ 2 ≤ edges A

variable {K e : ℝ}

theorem edge_mass (hk : 0 < K) (he : 0 < e) (h : 2 ≤ e*K) :
    (1-e/2) / K ≤ hit K 1 := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (1/K)) (exp_pos (-1/K)).le
  rw [← exp_add,neg_div,neg_add_cancel,exp_zero] at hh
  have hu : exp (-(1/K)) * (1+K) ≤ K := by
    calc
      _ = exp (-(1/K)) * (1/K+1) * K := by field_simp
      _ ≤ K := by simpa using mul_le_mul_of_nonneg_right hh hk.le
  rw [hit, Nat.cast_one,neg_div]
  apply (div_le_iff₀ hk).mpr
  apply le_of_mul_le_mul_right _ (show 0 < 1+K by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hu hk.le]

theorem existence (I : Type) [Fintype I] [Nonempty I] (hk : 0 < K) (he : 0 < e)
    (he' : e < 1) (hd : 2 ≤ e*K)
    (hm : scale I * base K e I ≤ 1/2) (hr : 8 * (scale I * base K e I) * K < e) :
    ∃ A : Grid I, Good K e A := by
  let w := scale I ^ 2
  have hw : 0 < w := by
    have : 0 < scale I := by unfold scale; exact_mod_cast Fintype.card_pos
    exact sq_pos_of_pos this
  have hg : (1-e)/K + (∑ A : Grid I, law K A * faults K e A) < hit K 1 := by
    apply lt_of_lt_of_le _ (edge_mass hk he hd)
    have hu := both_sides hk he I hm
    have ht : 4 * (scale I * base K e I) < (e/2)/K :=
      (lt_div_iff₀ hk).mpr (by linarith)
    linarith [show (1-e)/K+(e/2)/K = (1-e/2)/K by ring]
  by_contra! hn
  have hA (A : Grid I) : edges A ≤ (1-e)/K * w + faults K e A * w := by
    have ht := failures_pos K e A
    have hu := failures_pos K e (tr A)
    have hp : 0 ≤ faults K e A := add_nonneg ht hu
    by_cases hb : faults K e A < 1
    · unfold faults at hb
      have hh : edges A < (1-e)/K * w := by
        by_contra! hx
        exact hn A ⟨few (by linarith),few (by linarith),hx⟩
      exact hh.le.trans (le_add_of_nonneg_right (mul_nonneg hp hw.le))
    · have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hb) hw.le
      rw [one_mul] at hh
      exact (edges_le A).trans (hh.trans (le_add_of_nonneg_left
        (mul_nonneg (div_nonneg (sub_nonneg.mpr he'.le) hk.le) hw.le)))
  have hh := sum_le_sum (s := univ)
    (fun A _ => mul_le_mul_of_nonneg_left (hA A) (law_pos hk A))
  simp only [mul_add,← mul_assoc,sum_add_distrib,← sum_mul,law_norm,one_mul] at hh
  rw [mean_edges] at hh
  unfold w at *
  linarith [mul_lt_mul_of_pos_right hg hw]

end Graph
end Separation

#print axioms Separation.Graph.edge_mass
#print axioms Separation.Graph.existence
