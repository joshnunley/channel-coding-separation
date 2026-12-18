import Plateau

/-! A single code at each size is optimal for all the plateau channels. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

variable {k L : ℕ}

theorem cells_optimal (hk : 0 < k) (hL : 0 < L) :
    ∃ (e : Fin k → Cell L) (g : Atom L → Fin k),
      ∀ s ≤ L, code (plateau L s) e g = (min k s : ℕ) := by
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n+1 = min k L := ⟨min k L - 1,by omega⟩
  have hl : n < L := by omega
  have hu : n+1 ≤ k := by omega
  let e (i : Fin k) : Cell L := ⟨⟨n,hl⟩,residue (n+1) i.val (Nat.succ_pos _)⟩
  let g (z : Atom L) := Fin.castLE hu (residue (n+1) z.val (Nat.succ_pos _))
  refine ⟨e,g,?_⟩
  intro s hs
  have he (z : Atom L) : height s (e (g z)) z = ((min k s : ℕ):ℝ) := by
    have h : covers (e (g z)) z := by
      apply Fin.ext
      change z.val % (n+1) = z.val % (n+1) % (n+1)
      exact (Nat.mod_mod _ _).symm
    rw [height,if_pos h]
    change ((min (n+1) s : ℕ):ℝ) = _
    exact congrArg Nat.cast (by omega : min (n+1) s = min k s)
  apply mul_left_cancel₀ (atom_pos L).ne'
  rw [scale_plateau]
  simp [he,Atom]

end Prior
end Separation

#print axioms Separation.Prior.cells_optimal
