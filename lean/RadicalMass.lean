import ListUpper

/-! Eliminate the improper integral from every finite entry. Knowing
the mass covered by each codebook determines all individual masses
by triangular inversion on subsets. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N : ℕ}

theorem all_lists (N : ℕ) : ∑ s : Book N, mix s = √(N:ℝ) := by
  have h (s : Book N) : (if hit univ s then mix s else 0) = mix s := by
    by_cases hs : s = ∅
    · simp [hs,mix_empty]
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hs
    exact if_pos ((hits_iff _ _).mpr ⟨x,mem_univ _,hx⟩)
  simpa only [h,card_univ,Fintype.card_fin] using hit_count (univ : Book N)

theorem contained (s : Book N) : ∑ t ∈ s.powerset, mix t =
    √(N:ℝ) - √((N-s.card:ℕ):ℝ) := by
  have he : √((N-s.card:ℕ):ℝ) = ∑ t, if hit sᶜ t then mix t else 0 := by
    rw [hit_count,card_compl,Fintype.card_fin]
  have hh : s.powerset = univ.filter (fun t => t ⊆ s) := by ext; simp
  rw [he,← all_lists N,← sum_sub_distrib,hh,sum_filter]
  refine sum_congr rfl fun t _ => ?_
  have ht : Disjoint t sᶜ ↔ t ⊆ s := by simp [disjoint_left,Finset.subset_iff]
  by_cases h : t ⊆ s <;> simp [hit,ht,h]

def massAt (N j : ℕ) : ℝ :=
  if h : ∃ t : Book N, t.card = j then mix h.choose else 0

theorem mass_eq (s : Book N) : massAt N s.card = mix s := by
  have h : ∃ t : Book N, t.card = s.card := ⟨s,rfl⟩
  rw [massAt,dif_pos h]
  obtain ⟨σ,he⟩ := Equiv.Perm.exists_map_finset_eq h.choose s h.choose_spec
  exact (rename_weight σ h.choose).symm.trans (congrArg mix he)

theorem triangular {m : ℕ} (hm : m ≤ N) :
    massAt N m = √(N:ℝ) - √((N-m:ℕ):ℝ) -
      ∑ j ∈ range m, (m.choose j:ℝ) * massAt N j := by
  obtain ⟨s,_,_,hs⟩ := exists_subsuperset_card_eq (subset_univ (∅ : Book N))
    (show (∅ : Book N).card ≤ m by simp) (by simpa using hm)
  have h := contained s
  simp_rw [← mass_eq] at h
  rw [sum_powerset_apply_card,hs,sum_range_succ,Nat.choose_self,one_smul] at h
  simp only [nsmul_eq_mul] at h
  linarith

theorem gain_finite (N : ℕ) :
    gain N = ∑ j ∈ range (N+1), (N.choose j:ℝ) *
      (massAt N j * √((j:ℝ)/N)) := by
  have h := sum_powerset_apply_card (fun j => massAt N j * √((j:ℝ)/N)) (x := (univ : Book N))
  simpa only [powerset_univ,mass_eq,card_univ,Fintype.card_fin,nsmul_eq_mul,gain,size] using h

end Lists
end Separation


#print axioms Separation.Lists.contained
#print axioms Separation.Lists.triangular
#print axioms Separation.Lists.gain_finite
