import RootIntegral
import SubsetLaw

/-! The mass assigned to each nonempty subset. The zero-size event
is dropped before integrating. All resulting entries are finite. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Lists

open MeasureTheory
variable {N : ℕ}

def chance (t : ℝ) := event 1 t

def raw (s : Book N) (t : ℝ) : ℝ :=
  if s = ∅ then 0 else prob (chance t) s / t^2

def mix (s : Book N) := (∫ t in Set.Ioi 0, raw s t) / √π

theorem chance_bounds (t : ℝ) : 0 ≤ chance t ∧ chance t ≤ 1 :=
  ⟨event_nn zero_le_one t,event_le _ _⟩

theorem prob_pos (t : ℝ) (s : Book N) : 0 ≤ prob (chance t) s :=
  prob_nn (chance_bounds t).1 (chance_bounds t).2 s

theorem raw_nn (s : Book N) (t : ℝ) : 0 ≤ raw s t := by
  unfold raw
  split
  · exact le_rfl
  exact div_nonneg (prob_pos t s) (sq_nonneg _)

theorem raw_sum (a : Book N) (t : ℝ) :
    (∑ s, if hit a s then raw s t else 0) = kernel a.card t := by
  have hh (s : Book N) : (if hit a s then raw s t else 0) =
      (if hit a s then prob (chance t) s else 0) / t^2 := by
    by_cases h : s = ∅
    · simp [h,hit]
    by_cases he : hit a s <;> simp [he,h,raw]
  simp_rw [hh]
  rw [← sum_div,any_present]
  unfold chance kernel event
  rw [sub_sub_cancel,← Real.exp_nat_mul]
  ring_nf

theorem raw_integrable (s : Book N) : IntegrableOn (raw s) (Set.Ioi 0) := by
  have hm : Measurable (raw s) := by
    unfold raw
    by_cases hs : s = ∅
    · simp only [hs,if_true]
      exact measurable_const
    simp only [hs,if_false,prob,chance,event]
    fun_prop
  refine Integrable.mono' (integrable_kernel (show (0:ℝ) ≤ s.card by positivity))
    hm.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (raw_nn s t),← raw_sum s]
  have hi : raw s t = if hit s s then raw s t else 0 := by
    by_cases hs : s = ∅
    · simp [hs,raw]
    simp [hit,hs]
  exact hi.trans_le (single_le_sum (f := fun b => if hit s b then raw b t else 0)
    (fun b _ => by split; exact raw_nn _ _; exact le_rfl) (mem_univ s))

theorem mix_nn (s : Book N) : 0 ≤ mix s :=
  div_nonneg (integral_nonneg (raw_nn s)) (sqrt_nonneg _)

theorem mix_empty (N : ℕ) : mix (∅ : Book N) = 0 := by simp [mix,raw]

theorem mixture (f : Book N → ℝ) :
    (∑ s, mix s * f s) = (∫ t in Set.Ioi 0, ∑ s, raw s t * f s) / √π := by
  rw [integral_finsetSum _ (fun s _ => Integrable.mul_const (raw_integrable s) (f s)),sum_div]
  refine sum_congr rfl fun s _ => ?_
  rw [integral_mul_const,mix]
  ring

theorem hit_count (a : Book N) :
    (∑ s, if hit a s then mix s else 0) = √(a.card:ℝ) := by
  have h := mixture (fun s => if hit a s then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,raw_sum] at h
  rw [h,integral_kernel (by positivity),mul_div_cancel_left₀ _ (sqrt_pos_of_pos pi_pos).ne']

end Lists
end Separation

#print axioms Separation.Lists.raw_integrable
#print axioms Separation.Lists.hit_count
