import Rewire

/-! Resampling one coordinate. The swap trick works without choosing
an order or coordinates on the remaining product type. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I : Type} {Y : I → Type} [DecidableEq I] [Fintype I] [∀ i, Fintype (Y i)]

theorem repeat_sum (i : I) (f : (∀ j, Y j) → ℝ) :
    (∑ b, ∑ z, f (update b i z)) = (Fintype.card (Y i):ℝ) * ∑ b, f b := by
  let T := (∀ j, Y j) × Y i
  let r (a : T) : T := (update a.1 i a.2, a.1 i)
  have hr : Involutive r := by
    intro a
    simp [r]
  have he := Fintype.sum_equiv hr.toPerm (fun a : T => f (update a.1 i a.2))
    (fun a => f a.1) (fun _ => rfl)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simpa [mul_sum] using he

theorem fibers (i : I) [Nonempty (Y i)] (f g : (∀ j, Y j) → ℝ)
    (h : ∀ b, (∑ z, f (update b i z)) = ∑ z, g (update b i z)) :
    ∑ b, f b = ∑ b, g b := by
  apply mul_left_cancel₀ (show (Fintype.card (Y i) : ℝ) ≠ 0 from (Nat.cast_pos.mpr Fintype.card_pos).ne')
  rw [← repeat_sum,← repeat_sum]
  exact sum_congr rfl fun b _ => h b

end Causal
end Separation

#print axioms Separation.Causal.fibers
