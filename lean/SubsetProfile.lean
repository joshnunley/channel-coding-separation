import MixtureMass

/-! A finite channel sending a letter to a subset containing it. Each
distinct codeword contributes to the measure of the covered subsets. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists

variable {N k : ℕ}

def report (N : ℕ) (x : Fin N) (s : Book N) := if x ∈ s then mix s else 0

theorem report_valid (N : ℕ) : valid (report N) := by
  constructor
  · intro x s
    unfold report
    split
    · exact mix_nn _
    exact le_rfl
  · intro x
    simpa [hits_iff,report] using hit_count {x}

def letters (e : Fin k → Fin N) := univ.image e

theorem hit_letters (e : Fin k → Fin N) (s : Book N) :
    hit (letters e) s ↔ ∃ i, e i ∈ s := by simp [hits_iff,letters]

theorem letters_le (e : Fin k → Fin N) : (letters e).card ≤ min k N := by
  apply le_min
  · exact card_image_le.trans (by simp)
  · simpa using (letters e).card_le_univ

theorem use_letters (hN : 0 < N) (k : ℕ) :
    ∃ e : Fin k → Fin N, (letters e).card = min k N := by
  let e (i : Fin k) := Prior.residue N i.val hN
  refine ⟨e,le_antisymm (letters_le e) ?_⟩
  let z := Fin.castLE (min_le_right k N)
  have hh (i : Fin (min k N)) (_ : i ∈ univ) : z i ∈ letters e := by
    refine mem_image.mpr ⟨Fin.castLE (min_le_left k N) i,mem_univ _,Fin.ext ?_⟩
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt (min_le_right k N))
  have hi : Set.InjOn z (↑(univ : Finset (Fin (min k N)))) :=
    fun _ _ _ _ h => Fin.ext (congrArg (@Fin.val N) h)
  simpa using card_le_card_of_injOn z hh hi

theorem report_best (hN : 0 < N) (hk : 0 < k) : Best (report N) k (target N k) := by
  constructor
  · intro e d
    apply le_trans _ (Real.sqrt_le_sqrt (Nat.cast_le.mpr (letters_le e)))
    rw [← hit_count,code]
    refine sum_le_sum fun s _ => ?_
    by_cases h : e (d s) ∈ s
    · rw [report,if_pos h,if_pos ((hit_letters e s).mpr ⟨d s,h⟩)]
    rw [report,if_neg h]
    split
    · exact mix_nn _
    exact le_rfl
  obtain ⟨e,he⟩ := use_letters hN k
  have h (s : Book N) : ∃ i, hit (letters e) s → e i ∈ s := by
    by_cases hh : hit (letters e) s
    · obtain ⟨i,hi⟩ := (hit_letters e s).mp hh
      exact ⟨i,fun _ => hi⟩
    exact ⟨⟨0,hk⟩,fun ht => (hh ht).elim⟩
  choose d hd using h
  refine ⟨e,d,?_⟩
  rw [target,← he,← hit_count,code]
  refine sum_le_sum fun s _ => ?_
  split
  · rename_i hs
    rw [report,if_pos (hd s hs)]
  exact (report_valid N).1 _ _

theorem equal_profiles (hN : 0 < N) :
    valid (report N) ∧ valid (cells N) ∧ same (report N) (cells N) :=
  ⟨report_valid N,cells_valid N,same_of_best _ _ fun _ hk =>
    ⟨_,report_best hN hk,cells_best hN hk⟩⟩

end Lists
end Separation

#print axioms Separation.Lists.report_best
#print axioms Separation.Lists.equal_profiles
