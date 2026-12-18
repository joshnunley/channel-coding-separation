import RootCells

/-! A tangent bound is tight at each integer alphabet size.
One partition realizes the score even when there are more labels
than input letters. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists

open Prior
variable {N k : ℕ}

def target (N k : ℕ) := √((min k N : ℕ) : ℝ)

theorem scaled (e : Fin k → Cell N) (d : Atom N → Fin k) :
    (Nat.factorial N : ℝ) * code (cells N) e d = ∑ z, weight (e (d z)) z := by
  rw [code,mul_sum]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (atom_pos N).ne'

theorem tangent_bound (hk : 0 < k) (e : Fin k → Cell N) (d : Atom N → Fin k) :
    code (cells N) e d ≤ √(k:ℝ) := by
  let u := √(k:ℝ)
  have hu : 0 < u := by unfold u; positivity
  have he : u ^ 2 = k := Real.sq_sqrt (by positivity)
  apply le_of_mul_le_mul_left _ (atom_pos N)
  rw [scaled]
  calc
    _ ≤ ∑ z : Atom N, (u/2 + ∑ i, max (weight (e i) z - u/2) 0) := by
      refine sum_le_sum fun z _ => ?_
      have hi := single_le_sum (f := fun i => max (weight (e i) z - u/2) 0)
        (fun i _ => le_max_right _ _) (mem_univ (d z))
      linarith [(le_max_left _ _).trans hi]
    _ = (Nat.factorial N:ℝ) * (u/2) + ∑ i, ∑ z, max (weight (e i) z - u/2) 0 := by
      rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,sum_comm]
    _ ≤ (Nat.factorial N:ℝ) * (u/2) + ∑ _i : Fin k, (Nat.factorial N:ℝ)/(2*u) :=
      add_le_add le_rfl (sum_le_sum fun i _ => above_tangent (e i) hu)
    _ = (Nat.factorial N:ℝ) * u := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,← he]
      field_simp
      ring

theorem cells_best (hN : 0 < N) (hk : 0 < k) : Best (cells N) k (target N k) := by
  constructor
  · intro e d
    rcases le_total k N with h|h
    · rw [target,min_eq_left h]
      exact tangent_bound hk e d
    rw [target,min_eq_right h]
    apply le_of_mul_le_mul_left _ (atom_pos N)
    rw [scaled]
    have hh (z : Atom N) : weight (e (d z)) z ≤ √(N:ℝ) := by
      apply (weight_bounds _ _).2.1.trans
      exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (e (d z)).1.isLt)
    simpa [Atom] using sum_le_sum (s := univ) (fun z _ => hh z)
  · obtain ⟨n,hn⟩ : ∃ n : ℕ, n+1 = min k N := ⟨min k N - 1,by omega⟩
    have hn' : n < N := by omega
    have hu : n+1 ≤ k := by omega
    let e (i : Fin k) : Cell N := ⟨⟨n,hn'⟩,residue (n+1) i.val (Nat.succ_pos _)⟩
    let d (z : Atom N) := Fin.castLE hu (residue (n+1) z.val (Nat.succ_pos _))
    have he (z : Atom N) : weight (e (d z)) z = target N k := by
      have h : covers (e (d z)) z := by
        apply Fin.ext
        change z.val % (n+1) = z.val % (n+1) % (n+1)
        exact (Nat.mod_mod _ _).symm
      rw [weight,if_pos h,target,← hn]
      rfl
    refine ⟨e,d,?_⟩
    apply le_of_mul_le_mul_left _ (atom_pos N)
    rw [scaled]
    simp [he,Atom]

end Lists
end Separation

#print axioms Separation.Lists.tangent_bound
#print axioms Separation.Lists.cells_best
