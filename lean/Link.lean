import Geometric

/-! The finite comparison for one call. The four maps are the encoder
    and decoder of a channel code and the two ends of a noiseless call. -/

noncomputable section
open scoped Classical
open Finset
namespace Separation

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Split (X Y : Type) [Fintype X] [Fintype Y] where
  n : ℕ
  small : n < width X Y
  encode : Fin (n+1) → X
  decode : Y → Fin (n+1)
  send : X → Fin (n+1)
  read : Fin (n+1) → Y

structure Adapter (X Y : Type) where
  before : X → X
  after : Y → Y

def credit (W : X → Y → ℝ) (r : Split X Y) : ℝ :=
  (∑ y, W (r.encode (r.decode y)) y) / ((r.n:ℝ)+1)

def clear (r : Split X Y) (x : X) (y : Y) : ℝ := if r.read (r.send x) = y then 1 else 0

def useChannel (W : X → Y → ℝ) (d : Adapter X Y) (x : X) (y : Y) : ℝ :=
  ∑ b, if d.after b = y then W (d.before x) b else 0

variable (W : X → Y → ℝ) (F : Y → X → ℝ)

theorem credit_pos (hw : ∀ x y, 0 ≤ W x y) (r : Split X Y) : 0 ≤ credit W r :=
  div_nonneg (sum_nonneg fun y _ => hw _ y) (by positivity)

theorem clear_pos (r : Split X Y) (x : X) (y : Y) : 0 ≤ clear r x y := by
  unfold clear
  split <;> norm_num

omit [Fintype X] in
theorem use_pos (hw : ∀ x y, 0 ≤ W x y) (d : Adapter X Y) (x : X) (y : Y) :
    0 ≤ useChannel W d x y := by
  exact sum_nonneg fun b _ => by split; exact hw _ _; exact le_rfl

theorem clear_pair (r : Split X Y) :
    pair (clear r) F = ∑ x, F (r.read (r.send x)) x := by
  simp [pair,clear,ite_mul]

theorem adapted_pair (d : Adapter X Y) :
    pair (useChannel W d) F = ∑ x, ∑ b, W (d.before x) b * F (d.after b) x := by
  unfold pair useChannel
  apply sum_congr rfl
  intro x _
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

variable [Nonempty X] [Nonempty Y]

theorem width_pos (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] :
    0 < width X Y := lt_min Fintype.card_pos Fintype.card_pos

theorem one_upper (hw : ∀ x y, 0 ≤ W x y) (hf : ∀ y x, 0 ≤ F y x) :
    ∃ r : Split X Y, pair W F ≤ factor (width X Y) * (credit W r * pair (clear r) F) := by
  let value (i : ℕ) := score W (i+1) / ((i:ℝ)+1) * score F (i+1)
  obtain ⟨n,hn,hm⟩ := exists_max_image (range (width X Y)) value
    (nonempty_range_iff.mpr (width_pos X Y).ne')
  choose dec hd using realized W hw n
  choose snd hs using realized F hf n
  let r : Split X Y := ⟨n, mem_range.mp hn, fun i => pick W i.val, dec, snd, fun i => pick F i.val⟩
  refine ⟨r, ?_⟩
  have eq : credit W r * pair (clear r) F = value n := by
    rw [clear_pair]
    simp only [credit,r,hd,hs,value,score]
  have hp : 0 ≤ value n := by
    rw [← eq, clear_pair]
    exact mul_nonneg (credit_pos W hw r) (sum_nonneg fun _ _ => hf _ _)
  rw [eq]
  exact sharp W F hw hf hp (fun i hi => hm i (mem_range.mpr hi))

end Separation

#print axioms Separation.credit_pos
#print axioms Separation.clear_pos
#print axioms Separation.use_pos
#print axioms Separation.clear_pair
#print axioms Separation.adapted_pair
#print axioms Separation.width_pos
#print axioms Separation.one_upper
