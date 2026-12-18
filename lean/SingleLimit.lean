import SinglePrice

/-! The leading half belongs to the noiseless-link benchmark. The
witness uses a binary payoff, and the upper bound allows any payoff. -/
noncomputable section
open scoped Classical
open Finset Real
namespace Separation
open Separation.Tree
namespace Prediction

variable {A D X Y U Z : Type}
variable [Fintype A] [Fintype D] [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]

open Filter Topology

def experiments (N : ℕ) : Set ℝ :=
  {r | ∃ (A D X Y : Type) (_ : Fintype A) (_ : Fintype D) (_ : Fintype X) (_ : Fintype Y),
    Nonempty A ∧ Nonempty D ∧ Nonempty X ∧ Nonempty Y ∧ width X Y ≤ N ∧
    ∃ (W : X → Y → ℝ) (F : D → A → ℝ), valid W ∧ (∀ d a, 0 ≤ F d a) ∧
      0 < single W F ∧ best W F / single W F = r}

def singleMax (N : ℕ) := sSup (experiments N)

variable {N : ℕ} {a b : ℝ}

theorem single_bounds (hc : 0 < b) (hu : Bound N b) (hl : Attained N a) :
    a ≤ singleMax N ∧ singleMax N ≤ b := by
  apply interval
  · rintro _ ⟨A,D,X,Y,_,_,_,_,_,_,_,_,hn,W,F,hw,hf,hp,rfl⟩
    exact (div_le_iff₀ hp).mpr (benchmark_upper hc.le hu hn hw hf)
  obtain ⟨X,Y,_,_,hx,hy,hn,W,g,hw,hm,hp,hr⟩ := hl
  have hf (y : Y) (x : X) : 0 ≤ table g y x := by
    unfold table
    split
    · exact g.nonnegative _
    exact le_rfl
  have hs := benchmark_upper hc.le hu hn (W := W) ⟨hw,hm⟩ hf
  have ht : 0 < single W (table g) :=
    pos_of_mul_pos_right ((hp.trans_le ((maximum _ _).2 id id)).trans_le hs) hc.le
  exact ⟨_,⟨X,Y,X,Y,inferInstance,inferInstance,inferInstance,inferInstance,hx,hy,hx,hy,hn,
    W,table g,⟨hw,hm⟩,hf,ht,rfl⟩,(le_div_iff₀ ht).mpr (benchmark_lower hr)⟩

theorem single_finite (h : 128 ≤ log N) :
    log N/2 - 3*log (log N) - 8 ≤ singleMax N ∧ singleMax N ≤ 2+log N/2 :=
  single_bounds (by linarith) (bound_of_log N le_rfl) (sharpness N h)

theorem single_limit :
    Tendsto (fun N => singleMax N / log N) atTop (𝓝 (1/2)) := by
  apply scaled_limit
  intro ε he
  obtain ⟨n,h⟩ := leading_half he
  filter_upwards [eventually_ge_atTop n,log_grows.eventually_gt_atTop 0] with N hn ht
  exact ⟨ht,single_bounds (by positivity) (h N hn).1 (h N hn).2⟩

end Prediction
end Separation

#print axioms Separation.Prediction.single_finite
#print axioms Separation.Prediction.single_limit
