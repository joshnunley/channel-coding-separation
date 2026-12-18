import ListSymmetry

/-! Partition into blocks of size at most m, then pad each to exactly m.
One extra block suffices to avoid any divisibility assumption. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists


variable {N m n : ℕ}

theorem width_lists (N : ℕ) : width (Fin N) (Book N) = N := by
  have hh : Fintype.card (Fin N) ≤ Fintype.card (Book N) :=
    Fintype.card_le_of_injective (fun i => {i}) (fun _ _ h => singleton_injective h)
  rw [width,min_eq_left hh,Fintype.card_fin]

theorem blocks (hm : 0 < m) (h : m ≤ N) :
    ∃ n : ℕ, n < N ∧ n * m < N ∧ N ≤ (n+1)*m := by
  let n := (N-1)/m
  have hN := hm.trans_le h
  have hn : n*m < N :=
    lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  refine ⟨n,lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm) hn,hn,?_⟩
  have hq : N-1 < (n+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  omega

theorem block_cover (hm : 0 < m) (h : m ≤ N) (ht : N ≤ (n+1)*m) :
    ∃ (send : Fin N → Fin (n+1)) (read : Fin (n+1) → Book N),
      (∀ x, x ∈ read (send x)) ∧ ∀ i, (read i).card = m := by
  let send (x : Fin N) : Fin (n+1) :=
    ⟨x.val/m,(Nat.div_lt_iff_lt_mul hm).mpr (x.isLt.trans_le ht)⟩
  let bank (i : Fin (n+1)) := univ.filter (fun x => send x = i)
  let rem (x : Fin N) : Fin m := ⟨x.val%m, Nat.mod_lt _ hm⟩
  have size_bound (i : Fin (n+1)) : (bank i).card ≤ m := by
    have hi : Set.InjOn rem (↑(bank i)) := by
      intro x hx y hy he
      have hd : x.val/m = y.val/m :=
        congrArg Fin.val (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm)
      have hr : x.val%m = y.val%m := congrArg Fin.val he
      have hw := Nat.div_add_mod x.val m
      rw [hd,hr,Nat.div_add_mod] at hw
      exact Fin.ext hw.symm
    simpa using card_le_card_of_injOn rem (fun _ _ => mem_univ _) hi
  have hw (i : Fin (n+1)) := exists_subsuperset_card_eq (subset_univ (bank i))
    (size_bound i) (by simpa using h)
  choose read hr using hw
  exact ⟨send,read,fun x => (hr _).1 (mem_filter.mpr ⟨mem_univ x,rfl⟩),
    fun i => (hr i).2.2⟩

theorem rounding (hm : 0 < m) (ht : n*m < N) :
    √((n:ℝ)+1) ≤ √((N:ℝ)/m) + 1 := by
  have he : (n:ℝ) ≤ (N:ℝ)/m :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast ht.le)
  nlinarith [sqrt_nonneg ((N:ℝ)/m),sq_sqrt (show 0 ≤ (N:ℝ)/m by positivity),
    sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)]

end Lists
end Separation


#print axioms Separation.Lists.blocks
#print axioms Separation.Lists.block_cover
