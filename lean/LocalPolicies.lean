import Optima

/-! The information constraints of a scheduled team problem. A state
includes all private signals. The signal of each person is represented
by the index of an equivalence class, itself a state. Executing a local
policy can only depend on that signal and previously received letters. -/
noncomputable section
open scoped Classical
open Finset Function
namespace Separation
namespace Causal

variable {I J Ω : Type} {X Y U Z : I → Type} {A : J → Type}
variable [LinearOrder I]


structure Task (I Ω : Type) {J : Type} (A : J → Type) where
  fromWho : I → J
  toWho : I → J
  signal : J → Ω → Ω
  law : Ω → ℝ
  pay : Ω → (∀ j, A j) → ℝ
  nn : ∀ ω, 0 ≤ law ω
  prize : ∀ ω a, 0 ≤ pay ω a

abbrev Decisions (Ω : Type) (X Y : I → Type) {J : Type} (A : J → Type) :=
  (Ω → (∀ i, Y i) → (∀ i, X i)) × (Ω → (∀ i, Y i) → (∀ j, A j))

def localRules (g : Task I Ω A) (p : Decisions Ω X Y A) :=
  (∀ ω ω' b b' i, g.signal (g.fromWho i) ω = g.signal (g.fromWho i) ω' →
    (∀ k, k < i → g.toWho k = g.fromWho i → b k = b' k) →
    p.1 ω b i = p.1 ω' b' i) ∧
  (∀ ω ω' b b' j, g.signal j ω = g.signal j ω' →
    (∀ k, g.toWho k = j → b k = b' k) →
    p.2 ω b j = p.2 ω' b' j)

abbrev Policy (g : Task I Ω A) (X Y : I → Type) :=
  {p : Decisions Ω X Y A // localRules g p}

variable {g : Task I Ω A}

theorem policies [∀ i, Nonempty (X i)] [∀ j, Nonempty (A j)] :
    Nonempty (Policy g X Y) :=
  ⟨⟨(fun _ _ _ => Classical.arbitrary _,fun _ _ _ => Classical.arbitrary _),
    (by constructor <;> intros <;> rfl)⟩⟩

def wrap (p : Policy g X Y) (pre : ∀ i, X i → U i) (post : ∀ i, Z i → Y i) :
    Policy g U Z := by
  let virtual (b : ∀ i, Z i) := fun i => post i (b i)
  refine ⟨(fun ω b i => pre i (p.val.1 ω (virtual b) i),fun ω b => p.val.2 ω (virtual b)),?_⟩
  constructor
  · intro ω ω' b b' i he h
    exact congrArg (pre i) (p.property.1 _ _ _ _ _ he
      (fun k hk hw => congrArg (post k) (h k hk hw)))
  intro ω ω' b b' j he h
  exact p.property.2 _ _ _ _ _ he (fun k hw => congrArg (post k) (h k hw))

theorem past (p : Policy g X Y) (ω : Ω) (b : ∀ i, Y i) {i k : I} (h : k ≤ i)
    (z : Y i) : p.val.1 ω (update b i z) k = p.val.1 ω b k := by
  apply p.property.1 _ _ _ _ _ rfl
  intro l hl _
  exact update_of_ne (hl.trans_le h).ne _ _

end Causal
end Separation

#print axioms Separation.Causal.policies
#print axioms Separation.Causal.wrap
#print axioms Separation.Causal.past
