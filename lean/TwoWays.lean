import Scales

/-! One channel reveals its resolution and the other mixes on a common output space. -/

noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prior

namespace Setup

variable (s : Setup)

def showLevel (x : s.Letter) (y : s.Reply) :=
  if residue (s.K y.1) x.val (s.K_pos _) = y.2 then s.law y.1 else 0

def hideLevel (c : Cell s.L) (z : Atom s.L) :=
  ∑ t : s.Level, s.law t * plateau s.L (s.K t) c z

theorem show_valid : valid s.showLevel := by
  constructor
  · intro x y
    unfold showLevel
    split
    · exact (s.law_pos _).le
    exact le_rfl
  intro x
  rw [Fintype.sum_sigma]
  rw [← s.law_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single (residue (s.K t) x.val (s.K_pos _))]
  · exact if_pos rfl
  · exact fun y _ hy => if_neg (Ne.symm hy)
  · simp

theorem hide_valid : valid s.hideLevel := by
  constructor
  · intro c z
    exact sum_nonneg fun t _ =>
      mul_nonneg (s.law_pos t).le ((valid_plateau _ (s.K_pos _)).1 _ _)
  intro c
  unfold hideLevel
  rw [sum_comm]
  simp only [← mul_sum,(valid_plateau _ (s.K_pos _)).2,mul_one,s.law_sum]

theorem hide_score {k : ℕ} (e : Fin k → Cell s.L) (g : Atom s.L → Fin k) :
    code s.hideLevel e g = ∑ t : s.Level, s.law t * code (plateau s.L (s.K t)) e g := by
  unfold code hideLevel
  rw [sum_comm]
  simp only [mul_sum]

theorem hide_best {k : ℕ} (hk : 0 < k) : Best s.hideLevel k (s.profile k) := by
  constructor
  · intro e g
    rw [hide_score]
    exact sum_le_sum fun t _ =>
      mul_le_mul_of_nonneg_left (plateau_code (s.K_pos t) _ _) (s.law_pos t).le
  obtain ⟨e,g,h⟩ := cells_optimal hk s.L_pos
  refine ⟨e,g,?_⟩
  rw [hide_score]
  exact le_of_eq (sum_congr rfl fun t _ => by rw [h _ (s.K_le t)])

theorem show_score {k : ℕ} (e : Fin k → s.Letter) (g : s.Reply → Fin k) :
    code s.showLevel e g = ∑ t : s.Level, s.law t *
      ∑ y : Fin (s.K t), if residue (s.K t) (e (g ⟨t,y⟩)).val (s.K_pos _) = y
                          then (1:ℝ) else 0 := by
  unfold code
  rw [Fintype.sum_sigma]
  simp only [showLevel,mul_sum,mul_ite,mul_zero,mul_one]

theorem show_best {k : ℕ} (hk : 0 < k) : Best s.showLevel k (s.profile k) := by
  constructor
  · intro e g
    rw [show_score]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (s.law_pos t).le
    exact count_le (fun i => residue (s.K t) (e i).val (s.K_pos _)) (fun y => g ⟨t,y⟩)
  let e (i : Fin k) := residue s.L i.val s.L_pos
  let g (y : s.Reply) : Fin k := residue k y.2.val hk
  refine ⟨e,g,?_⟩
  rw [show_score]
  refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (s.law_pos t).le
  apply count_ge (fun i => residue (s.K t) (e i).val (s.K_pos _)) (fun y => g ⟨t,y⟩)
  intro y hy
  apply Fin.ext
  change y.val % k % s.L % s.K t = y.val
  rw [Nat.mod_mod_of_dvd _ (s.K_dvd t),Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt y.isLt]

theorem matching : same s.showLevel s.hideLevel := by
  apply same_of_best
  intro k hk
  exact ⟨s.profile k,s.show_best hk,s.hide_best hk⟩

end Setup

end Prior
end Separation

#print axioms Separation.Prior.Setup.show_valid
#print axioms Separation.Prior.Setup.hide_valid
#print axioms Separation.Prior.Setup.hide_score
#print axioms Separation.Prior.Setup.hide_best
#print axioms Separation.Prior.Setup.show_score
#print axioms Separation.Prior.Setup.show_best
#print axioms Separation.Prior.Setup.matching
