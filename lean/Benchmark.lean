import Erasure

/-! Every separated score is at most n + 5 in the same units as
    the weighted task. The erasure column contributes at most one. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Blocks

variable {n : ℝ}
abbrev Scheme (n : ℝ) := Split (Side n) (Option (Side n))

def B (r : Scheme n) := (r.n:ℝ)+1

theorem task_linear (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (r : Scheme n) :
    pair (clear r) (task A) ≤ B r := by
  rw [clear_pair]
  calc
    _ ≤ ∑ x, ∑ i, task A (r.read i) x := by
      refine sum_le_sum fun x _ => ?_
      exact single_le_sum (f := fun i => task A (r.read i) x)
        (fun _ _ => task_nn hn _ _ _) (mem_univ (r.send x))
    _ ≤ ∑ _ : Fin (r.n+1), (1:ℝ) := by
      rw [sum_comm]
      exact sum_le_sum fun _ _ => column hn ha _
    _ = _ := by simp [B]

theorem task_sqrt (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (r : Scheme n) :
    pair (clear r) (task A) ≤ constant n * √(B r) := by
  let s := eraseNone (univ.image r.read)
  have hs : (s.card:ℝ) ≤ B r := by
    have h := (card_eraseNone_le _).trans (card_image_le (s := univ) (f := r.read))
    rw [card_univ,Fintype.card_fin] at h
    unfold B s
    exact_mod_cast h
  rw [clear_pair]
  refine le_trans ?_ (list_bound hn ha s (by unfold B; positivity) hs)
  apply sum_le_sum
  intro x _
  cases he : r.read (r.send x) with
  | none => exact reward_pos hn _ _ _
  | some y =>
    exact chosen hn _ _ _ y (mem_eraseNone.mpr (he ▸ mem_image_of_mem r.read (mem_univ _)))

theorem credit_sqrt (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (r : Scheme n) :
    credit (channel A) r ≤ (1 + constant n * √(B r)) / B r := by
  let s := univ.image r.encode
  have hs : (s.card:ℝ) ≤ B r := by
    have h := card_image_le (s := univ) (f := r.encode)
    rw [card_univ,Fintype.card_fin] at h
    unfold B s
    exact_mod_cast h
  apply div_le_div_of_nonneg_right _ (by unfold B; positivity : 0 ≤ B r)
  rw [Fintype.sum_option]
  refine add_le_add (erasure_le hn _ _) ?_
  refine le_trans ?_ (list_bound hn (valid_flip ha) s (by unfold B; positivity) hs)
  apply sum_le_sum
  intro y _
  rw [channel, ← entry_swap]
  exact chosen hn _ _ _ _ (mem_image_of_mem _ (mem_univ _))

theorem separated (hn : 128 ≤ n) {A : Family n} (ha : Valid A) (r : Scheme n) :
    credit (channel A) r * pair (clear r) (task A) ≤ n + 5 := by
  let z := pair (clear r) (task A)
  have hz : 0 ≤ z := by
    unfold z
    rw [clear_pair]
    exact sum_nonneg fun _ _ => task_nn hn _ _ _
  have hp : 0 < B r := by unfold B; positivity
  have hn' : 0 < n := by linarith
  have hc : 0 ≤ constant n := by unfold constant; positivity
  apply (mul_le_mul_of_nonneg_right (credit_sqrt hn ha r) hz).trans
  apply le_trans _ (unit_constant hn)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,add_mul,one_mul,add_mul,one_mul,add_comm]
  refine add_le_add ?_ (task_linear hn ha r)
  refine (mul_le_mul_of_nonneg_left (task_sqrt hn ha r)
    (mul_nonneg hc (sqrt_nonneg _))).trans ?_
  rw [← sq,mul_pow,sq_sqrt hp.le]

end Blocks
end Separation

#print axioms Separation.Blocks.task_linear
#print axioms Separation.Blocks.task_sqrt
#print axioms Separation.Blocks.credit_sqrt
#print axioms Separation.Blocks.separated
