import Uniform
import Domination

/-! Uniform dominance implies simultaneous pointwise domination up to a logarithmic factor. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {X Y U Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable (W : X → Y → ℝ) (V : U → Z → ℝ) (F : Y → X → ℝ)

theorem simulate_code (hv : valid V) (hf : ∀ y x, 0 ≤ F y x)
    (hd : Dominates V W) (r : Split X Y) :
    ∃ (e : X → U) (d : Z → Y), credit W r * pair (clear r) F ≤ run V F e d := by
  obtain ⟨f,g,hg⟩ := hd (r.n+1) (Nat.succ_pos _) r.encode r.decode
  let e (j : Fin (r.n+1)) (x : X) := f (j + r.send x)
  let d (j : Fin (r.n+1)) (z : Z) := r.read (g z - j)
  let val (j : Fin (r.n+1)) := run V F (e j) (d j)
  obtain ⟨j,_,hj⟩ := exists_max_image univ val univ_nonempty
  refine ⟨e j,d j,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < (r.n:ℝ)+1 by positivity)
  rw [← mul_assoc,credit,mul_div_cancel₀ _ (by positivity),clear_pair]
  have hs := mul_le_mul_of_nonneg_right hg
    (sum_nonneg (s := univ) (fun x _ => hf (r.read (r.send x)) x))
  have he := sum_le_sum hj
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ] at he
  refine hs.trans (le_trans ?_ he)
  unfold code val run
  rw [sum_comm (s := (univ : Finset (Fin (r.n+1)))) (t := (univ : Finset X)),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun z _ => ?_
  let i := g z - r.send x
  refine le_trans ?_ (single_le_sum
    (fun l _ => mul_nonneg (hv.1 (e l x) z) (hf (d l z) x)) (mem_univ i))
  simp [i,e,d]

variable [Nonempty X] [Nonempty Y]

theorem order_upper (hw : valid W) (hv : valid V) (hd : Dominates V W)
    (hf : ∀ y x, 0 ≤ F y x) :
    ∃ (e : X → U) (d : Z → Y), pair W F ≤ factor (width X Y) * run V F e d := by
  obtain ⟨r,hr⟩ := one_upper W F hw.1 hf
  obtain ⟨e,d,he⟩ := simulate_code W V F hv hf hd r
  exact ⟨e,d,hr.trans (mul_le_mul_of_nonneg_left he (factor_pos _))⟩

def mapEnds (p : (X → U) × (Z → Y)) (x : X) (y : Y) :=
  ∑ z, if p.2 z = y then V (p.1 x) z else 0

omit [Nonempty X] [Nonempty Y] in
theorem endpoints (p : (X → U) × (Z → Y)) :
    pair (mapEnds V p) F = run V F p.1 p.2 := by
  unfold pair mapEnds run
  refine sum_congr rfl fun _ _ => ?_
  simp only [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

theorem order_mixture [Fintype U] (hw : valid W) (hv : valid V) (hd : Dominates V W) :
    ∃ A ∈ convexHull ℝ (Set.range (fun p : (X → U) × (Z → Y) =>
      factor (width X Y) • mapEnds V p)), W ≤ A := by
  apply dominate
  intro G hg
  obtain ⟨e,d,he⟩ := order_upper W V G hw hv hd hg
  refine ⟨(e,d),?_⟩
  rw [pair_scale,endpoints]
  exact he

end Tree
end Separation

#print axioms Separation.Tree.simulate_code
#print axioms Separation.Tree.order_upper
#print axioms Separation.Tree.endpoints
#print axioms Separation.Tree.order_mixture
