import Shift

/-! A fixed protocol is linear with nonnegative coefficients in any one
    call when all other kernels are fixed and nonnegative. -/

noncomputable section
open scoped Classical
open Finset Function
namespace Separation

variable {I : Type} {X Y : I → Type}
variable [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

abbrev Kernels (X Y : I → Type) := ∀ i, X i → Y i → ℝ

def NN (W : Kernels X Y) := ∀ i x y, 0 ≤ W i x y

def Positive (G : Kernels X Y → ℝ) :=
  ∀ (W : Kernels X Y), NN W → ∀ i : I, ∃ F : Y i → X i → ℝ,
    (∀ y x, 0 ≤ F y x) ∧ ∀ V, G (update W i V) = pair V F

variable {Z : I → Type}

def mix (W : Kernels X Y) (V : ∀ i, Z i → X i → Y i → ℝ)
    (s : Finset I) (z : ∀ i, Z i) : Kernels X Y :=
  fun i => if i ∈ s then V i (z i) else W i

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
theorem mix_insert (W : Kernels X Y) (V : ∀ i, Z i → X i → Y i → ℝ)
    (s : Finset I) (z : ∀ i, Z i) (i : I) (a : Z i) :
    mix W V (insert i s) (update z i a) = update (mix W V s z) i (V i a) := by
  funext j
  by_cases he : j = i
  · subst j
    simp [mix]
  · simp [mix,he]

theorem update_prod (s : Finset I) (c : ∀ i, Z i → ℝ)
    (z : ∀ i, Z i) (i : I) (hi : i ∉ s) (a : Z i) :
    (∏ j ∈ insert i s, c j (update z i a j)) = c i a * ∏ j ∈ s, c j (z j) := by
  rw [prod_insert hi,update_self]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have he : j ≠ i := by rintro rfl; contradiction
  simp [he]

variable [∀ i, Nonempty (Z i)]

theorem iterate_on (W : Kernels X Y) (hw : NN W) {G : Kernels X Y → ℝ} (hg : Positive G)
    (V : ∀ i, Z i → X i → Y i → ℝ) (hv : ∀ i z x y, 0 ≤ V i z x y)
    (l r : ∀ i, Z i → ℝ) (hl : ∀ i z, 0 ≤ l i z) (hr : ∀ i z, 0 ≤ r i z)
    (step : ∀ i (F : Y i → X i → ℝ), (∀ y x, 0 ≤ F y x) →
      ∃ a : Z i, l i a * pair (W i) F ≤ r i a * pair (V i a) F)
    (s : Finset I) :
    ∃ z : ∀ i, Z i, (∏ i ∈ s, l i (z i)) * G W ≤ (∏ i ∈ s, r i (z i)) * G (mix W V s z) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => Classical.arbitrary _, ?_⟩
    unfold mix
    simp
  | @insert i s hi ih =>
    obtain ⟨z,hz⟩ := ih
    let M := mix W V s z
    have hm : NN M := by
      intro j x y
      unfold M mix
      split
      · exact hv _ _ _ _
      · exact hw _ _ _
    obtain ⟨F,hf,he⟩ := hg M hm i
    obtain ⟨a,ha⟩ := step i F hf
    have same : update M i (W i) = M := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [M,mix,hi]
      · simp [hj]
    rw [← he,← he,same] at ha
    refine ⟨update z i a,?_⟩
    rw [update_prod s l z i hi,update_prod s r z i hi,mix_insert,mul_assoc]
    refine (mul_le_mul_of_nonneg_left hz (hl i a)).trans ?_
    rw [← mul_assoc,mul_comm (l i a),mul_assoc, mul_comm (r i a),mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (prod_nonneg fun j _ => hr j _)

end Separation

#print axioms Separation.mix_insert
#print axioms Separation.update_prod
#print axioms Separation.iterate_on
