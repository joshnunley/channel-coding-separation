import Link

/-! Lower comparison. Averaging a cyclic relabelling makes the probability
    of correct decoding independent of the particular label to be sent. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

variable (W : X → Y → ℝ) (F : Y → X → ℝ) (r : Split X Y)

def shift (j : Fin (r.n+1)) : Adapter X Y where
  before x := r.encode (j + r.send x)
  after b := r.read (r.decode b - j)

theorem shift_column (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x)
    (x : X) (b : Y) :
    W (r.encode (r.decode b)) b * F (r.read (r.send x)) x ≤
      ∑ j : Fin (r.n+1), W ((shift r j).before x) b * F ((shift r j).after b) x := by
  let j := r.decode b - r.send x
  refine le_trans ?_ (single_le_sum (fun _ _ => mul_nonneg (hw _ _) (hf _ _)) (mem_univ j))
  simp [j,shift]

theorem shift_sum (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) :
    ((r.n:ℝ)+1) * (credit W r * pair (clear r) F) ≤
      ∑ j : Fin (r.n+1), pair (useChannel W (shift r j)) F := by
  rw [← mul_assoc,credit,mul_div_cancel₀ _ (by positivity),clear_pair]
  simp_rw [adapted_pair]
  rw [sum_comm (s := (univ : Finset (Fin (r.n+1)))) (t := (univ : Finset X)), mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,sum_mul]
  exact sum_le_sum fun b _ => shift_column W F r hw hf x b

theorem one_lower (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) :
    ∃ d : Adapter X Y, credit W r * pair (clear r) F ≤ pair (useChannel W d) F := by
  let gainAt (j : Fin (r.n+1)) := pair (useChannel W (shift r j)) F
  obtain ⟨i,_,hi⟩ := exists_max_image univ gainAt univ_nonempty
  refine ⟨shift r i, ?_⟩
  have hh := (shift_sum W F r hw hf).trans (sum_le_sum hi)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

end Separation

#print axioms Separation.shift_column
#print axioms Separation.shift_sum
#print axioms Separation.one_lower
