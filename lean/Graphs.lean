import Bits

/-! The row product law, its transpose symmetry and its transform. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Graph

variable {I : Type} [Fintype I]

abbrev Grid (I : Type) := I → I → Bool

def tr (A : Grid I) (i j : I) := A j i

def law (K : ℝ) (A : Grid I) := ∏ i, weight K (A i)

def degree (s : Finset I) (A : Grid I) := ∑ i, touches s (A i)

def edges (A : Grid I) := ∑ i, degree {i} A

def scale (I : Type) [Fintype I] : ℝ := Fintype.card I

theorem law_pos {K : ℝ} (hk : 0 < K) (A : Grid I) : 0 ≤ law K A :=
  prod_nonneg fun _ _ => weight_pos hk _

theorem law_norm (K : ℝ) : (∑ A : Grid I, law K A) = 1 := by
  unfold law
  rw [← Fintype.prod_sum (fun _ : I => weight (I := I) K)]
  simp only [norm,prod_const_one]

theorem symmetric (K : ℝ) (f : Grid I → ℝ) :
    (∑ A, law K A * f (tr A)) = ∑ A, law K A * f A := by
  let e : Equiv.Perm (Grid I) := Function.Involutive.toPerm tr (fun _ => rfl)
  apply Fintype.sum_equiv e
  intro A
  change law K A * f (tr A) = law K (tr A) * f (tr A)
  have he : law K A = law K (tr A) := by
    unfold law weight tr
    rw [prod_comm]
  rw [he]

theorem degree_le (s : Finset I) (A : Grid I) : degree s A ≤ scale I := by
  refine (sum_le_sum fun i _ => (touches_bound s (A i)).2).trans ?_
  simp [scale]

theorem edges_le (A : Grid I) : edges A ≤ scale I ^ 2 := by
  refine (sum_le_sum fun i _ => degree_le {i} A).trans ?_
  simp [scale,sq]

theorem mgf (K t : ℝ) (s : Finset I) :
    (∑ A : Grid I, law K A * exp (t * degree s A)) =
      (1 + (exp t - 1) * hit K s.card) ^ Fintype.card I := by
  simp only [law,degree,mul_sum,exp_sum,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : I) (r : I → Bool) =>
    weight K r * exp (t * touches s r))]
  simp only [transform,prod_const,card_univ]

theorem mean_bitset (K : ℝ) (s : Finset I) :
    (∑ r, weight K r * touches s r) = hit K s.card := by
  have hh := miss_identity K s
  simp only [mul_sub,mul_one,sum_sub_distrib,norm] at hh
  unfold hit
  linarith

theorem mean_row (K : ℝ) (s : Finset I) (j : I) :
    (∑ A : Grid I, law K A * touches s (A j)) = hit K s.card := by
  let w (i : I) (r : I → Bool) := if i = j then weight K r * touches s r else weight K r
  have he (A : Grid I) : law K A * touches s (A j) = ∏ i, w i (A i) := by
    unfold law
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ (fun i => w i (A i)) (mem_univ j)]
    have eq : (∏ i ∈ univ.erase j, w i (A i)) = ∏ i ∈ univ.erase j, weight K (A i) :=
      prod_congr rfl fun i hi => if_neg (mem_erase.mp hi).1
    rw [eq,show w j (A j) = weight K (A j) * touches s (A j) from if_pos rfl]
    ring
  simp_rw [he]
  rw [← Fintype.prod_sum w]
  simp only [w,sum_ite_irrel,mean_bitset,norm]
  exact Fintype.prod_ite_eq' j (fun _ => hit K s.card)

theorem mean_edges (K : ℝ) : (∑ A : Grid I, law K A * edges A) = scale I ^ 2 * hit K 1 := by
  simp only [edges,degree,mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s := (univ : Finset (Grid I))) (t := (univ : Finset I))]
  simp only [mean_row,card_singleton,sum_const,card_univ,nsmul_eq_mul,scale]
  ring

end Graph
end Separation

#print axioms Separation.Graph.law_pos
#print axioms Separation.Graph.law_norm
#print axioms Separation.Graph.symmetric
#print axioms Separation.Graph.degree_le
#print axioms Separation.Graph.edges_le
#print axioms Separation.Graph.mgf
#print axioms Separation.Graph.mean_bitset
#print axioms Separation.Graph.mean_row
#print axioms Separation.Graph.mean_edges
