import BackUpper

/-! Replace the first k minus 2^h nodes by their two children. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
namespace Tree

variable {m h k : ℕ}

theorem twice_mod (i : ℕ) (l : ℕ) (hl : 0 < l) :
    i % (l*2) ≤ i % l + l := by
  have ht := Nat.mod_lt i (show 0 < l*2 by omega)
  let j := i % (l*2)
  have hv : j % l = i % l := Nat.mod_mod_of_dvd _ (dvd_mul_right _ 2)
  change j ≤ _
  change j < l*2 at ht
  by_cases hh : j < l
  · rw [Nat.mod_eq_of_lt hh] at hv
    omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt hh),Nat.mod_eq_of_lt (by omega)] at hv
  omega

def refineCode (hm : h < m) (i : Fin k) : Node m :=
  if (cut h i.val).val < k - b h then ⟨⟨h+1,by omega⟩, cut (h+1) i.val⟩
  else ⟨⟨h,by omega⟩, cut h i.val⟩

def refineRead (hl : b h ≤ k) (z : Leaf m) : Fin k :=
  if hs : (cut h z.val).val < k - b h then
    ⟨(cut (h+1) z.val).val,by
      have hh : (cut (h+1) z.val).val ≤ (cut h z.val).val + b h := by
        unfold cut
        simp only [b_step]
        exact twice_mod _ _ (b_pos h)
      omega⟩
  else ⟨(cut h z.val).val, lt_of_lt_of_le (cut _ _).isLt hl⟩

theorem refine_density (hm : h < m) (hl : b h ≤ k) (z : Leaf m) :
    density (refineCode hm (refineRead hl z)) z =
      if (cut h z.val).val < k - b h then a (h+1) else a h := by
  by_cases hs : (cut h z.val).val < k - b h
  · rw [refineRead,dif_pos hs,refineCode,if_pos hs]
    simp only [cut_cut (Nat.le_succ h),hs,if_true,cut_cut (le_refl (h+1))]
    exact if_pos rfl
  · rw [refineRead,dif_neg hs,refineCode,if_neg hs]
    simp only [cut_cut (le_refl h),hs,if_false]
    exact if_pos rfl

theorem partial_sum {l d : ℕ} (hd : d ≤ l) (v u : ℝ) :
    (∑ i : Fin l, if i.val < d then v else u) = l * u + d * (v-u) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < d then v else u)]
  have hh (i : ℕ) : (if i < d then v else u) = u + if i < d then v-u else 0 := by
    split <;> ring
  simp_rw [hh]
  have he : (range l).filter (· < d) = range d := by
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,← sum_filter,he]
  simp [mul_sub]

theorem refine_attains (hm : h < m) (hl : b h ≤ k) (hu : k ≤ b (h+1)) :
    code (back m) (refineCode hm) (refineRead hl) = curve m k := by
  apply mul_left_cancel₀ (b_real m).ne'
  rw [scaled_code]
  simp_rw [refine_density]
  have hs : k - b h ≤ b h := by rw [b_step] at hu; omega
  rw [prefix_sum (le_of_lt hm) (fun i => if i.val < k - b h then a (h+1) else a h),
    partial_sum hs,Nat.cast_sub hl,curve_line hm hl hu,offset,← grad_inc,b_step,Nat.cast_mul]
  have hp := b_real h
  push_cast
  field_simp
  ring

end Tree
end Separation

#print axioms Separation.Tree.twice_mod
#print axioms Separation.Tree.refine_density
#print axioms Separation.Tree.partial_sum
#print axioms Separation.Tree.refine_attains
