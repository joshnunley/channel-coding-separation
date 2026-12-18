import Birth

/-! Weighted estimates on both sides of the first containing level. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

theorem born_in (x : s.Letter) : s.birth x ≤ s.d := s.born x.isLt

theorem earlier (x : s.Letter) :
    (∑ i : s.Level, if i.val ≤ s.birth x then s.weight i * s.K i else 0) * s.p x ≤
      s.r / (s.r - 1) := by
  simp_rw [s.mass]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ s.birth x then s.r^i else 0),← sum_filter]
  have he : (range (s.d+1)).filter (· ≤ s.birth x) = range (s.birth x+1) := by
    ext i
    simp only [mem_filter,mem_range]
    have hh := s.born_in x
    omega
  rw [he,p,← div_eq_mul_inv]
  have hr := sub_pos.mpr s.above
  rw [div_le_div_iff₀ (pow_pos s.r_pos _) hr]
  have ht := sum_range_sub (fun i => s.r^i) (s.birth x+1)
  simp only [pow_succ,pow_zero,sum_sub_distrib,← sum_mul] at ht
  linarith

theorem later (x : s.Letter) :
    (∑ i : s.Level, if s.birth x < i.val then s.weight i else 0) ≤
      s.weight (s.birth x) * (s.ratio / (1-s.ratio)) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if s.birth x < i then s.weight i else 0),
    ← sum_filter]
  have he : (range (s.d+1)).filter (s.birth x < ·) = Ico (s.birth x+1) (s.d+1) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    omega
  rw [he,sum_Ico_eq_sub _ (Nat.succ_le_succ (s.born_in x)),← mul_div_assoc,
    le_div_iff₀ (sub_pos.mpr s.ratio_lt)]
  have hf (n : ℕ) : (∑ i ∈ range n, s.weight i) * (1-s.ratio) = 1 - s.weight n := by
    have ht := sum_range_sub' s.weight n
    simp only [weight,pow_succ,pow_zero,sum_sub_distrib,← sum_mul] at ht
    unfold weight
    linarith
  rw [sub_mul,hf,hf,show s.weight (s.birth x+1) = s.weight (s.birth x) * s.ratio
    from pow_succ _ _]
  linarith [s.weight_pos (s.d+1)]

theorem one_group (i : s.Level) :
    (∑ x : s.Letter, if s.birth x = i.val then s.p x * s.weight (s.birth x) else 0) ≤ 1 := by
  let a := univ.filter (fun x : s.Letter => s.birth x = i.val)
  have hm (x : s.Letter) (hx : x ∈ a) : x.val ∈ range (s.K i) := by
    rw [mem_range,← (mem_filter.mp hx).2]
    exact s.at_birth x
  have hc : a.card ≤ s.K i := by
    simpa using card_le_card_of_injOn Fin.val hm (fun _ _ _ _ h => Fin.ext h)
  rw [← sum_filter]
  calc
    _ = ∑ _x ∈ a, (s.r ^ i.val)⁻¹ * s.weight i := by
      refine sum_congr rfl fun x hx => ?_
      simp only [p,(mem_filter.mp hx).2]
    _ ≤ (s.K i:ℝ) * ((s.r ^ i.val)⁻¹ * s.weight i) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (mul_pos (inv_pos.mpr (pow_pos s.r_pos _)) (s.weight_pos _)).le
    _ = 1 := by
      rw [mul_left_comm,mul_comm (s.K i:ℝ),s.mass,inv_mul_cancel₀ (pow_pos s.r_pos _).ne']

theorem groups : (∑ x, s.p x * s.weight (s.birth x)) ≤ s.d + (1:ℝ) := by
  have ht := sum_le_sum (s := univ) (fun i _ => s.one_group i)
  rw [sum_comm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_succ] at ht
  refine le_trans (sum_le_sum fun x _ => ?_) ht
  let j : s.Level := ⟨s.birth x,Nat.lt_succ_of_le (s.born_in x)⟩
  rw [sum_eq_single j]
  · exact le_of_eq (if_pos rfl).symm
  · exact fun i _ hi => if_neg (fun he => hi (Fin.ext he.symm))
  · simp

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.born_in
#print axioms Separation.Prior.Setup.earlier
#print axioms Separation.Prior.Setup.later
#print axioms Separation.Prior.Setup.one_group
#print axioms Separation.Prior.Setup.groups
