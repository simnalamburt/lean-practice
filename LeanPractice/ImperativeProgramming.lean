module

-- There are multiple ways to do imperative programming in Lean.


-- Simple IO monad example of 0 + 1 + 2 + ... + 99 = 4950
def ref_practice : IO Unit := do
  let sum ← IO.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  IO.println s!"Hello, {← sum.get}"
#eval ref_practice


-- Simple ST monad example of 0 + 1 + 2 + ... + 99 = 4950
def st_practice (σ: Type) : ST σ Nat := do
  let sum : ST.Ref σ Nat ← ST.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  return ← sum.get
#guard runST st_practice = 4950


-- Simple StateM monad example of 0 + 1 + 2 + ... + 99 = 4950
def statem_practice : StateM Nat Nat := do
  for i in [0:100] do
    let current ← get
    set (current + i)
  get
#guard (statem_practice.run 0).1 = 4950


-- Simple Id monad example of 0 + 1 + 2 + ... + 99 = 4950
def id_practice : Nat := Id.run do
  let mut sum := 0
  for i in [0:100] do
    sum := sum + i
  return sum
#guard id_practice = 4950


-- Using the `Id` monad is essentially equivalent to defining a pure function.
example : id_practice = 4950 := by
  simp [id_practice]
  rfl


-- The same proof can be applied to functions that use the `StateM` monad.
-- Although this example doesn't demonstrate it, the `StateM` monad also
-- supports implicit state passing between functions, which the `Id` monad does
-- not.
example : statem_practice.run 0 = (4950, 4950) := by
  simp [statem_practice]
  rfl


-- Unlike `Id` or `StateM` monad, some of the primitive operations of the `ST`
-- monad are opaque. If the computation requires evaluating any of the following
-- primitives, we can no longer prove the result by reduction alone:
--
-- - ST.Prim.mkRef
-- - ST.Prim.Ref.get
-- - ST.Prim.Ref.swap
--
-- Instead, we can use a tactic such as `native_decide`, which requires trusting
-- the Lean compiler.
example : runST st_practice = 4950 := by
  native_decide


-- From Haskell School discord:
--
--     <@damhiya> exception에 대한 얘기가 나와서 말인데, 1st class
--     continuation이 있는 언어에서 생기는 신기한 현상이 있어요
--     https://people.mpi-sws.org/~dreyer/papers/stslr/journal.pdf
--
--         e1, e2 : (unit → unit) → int
--         e1 = let x = ref 0 in
--              λf. (x := 0; f 〈〉; x := 1; f 〈〉; !x)
--         e2 = λf. (f 〈〉; f 〈〉; 1)
--
--     이 두 프로그램은 1st class continuation이 없는 언어에서는 항상 같은
--     프로그램인데, 1st class continuation이 있는 언어에서는 달라요
--
--     <@simnalamburt> 1st class continuation이 있으면 f〈〉 f〈〉 사이의
--     무언가를 캡처하는게 가능하니 다르다 이거죠?
--
--     <@damhiya> 네, 그런데 사실 1st class continuation이 없을 때 두 프로그램이
--     항상 같은 이유도 생각보다 비자명해요
--     e1에서 reference x에 대한 코드상의 대입은 x := 0, x := 1에서 한번씩만
--     일어날것 처럼 보이지만 사실 f를 호출한 사이에 x에 대입이 일어날 수 있어요
--
-- Reference: https://discord.com/channels/687195275974017051/1034721588093919263/1433741302800977961

-- The reference belongs to the closure. Every call, including re-entry,
-- resets the same cell before invoking the callback.
namespace Reentry

abbrev G (m : Type → Type) := (Unit → m Unit) → m Nat

-- Share the two program bodies between ST and the pure model below.
def e1 {m : Type → Type} [Monad m] (write : Nat → m Unit) (read : m Nat) : G m :=
  fun f => do
    write 0
    f ()
    write 1
    f ()
    read

def e2 {m : Type → Type} [Monad m] : G m :=
  fun f => do
    f ()
    f ()
    return 1

def mkE1 {σ} : ST σ (G (ST σ)) := do
  let x : ST.Ref σ Nat ← ST.mkRef 0
  return e1 x.set x.get

-- A restricted model of the example in Dreyer et al., §5.
-- Callbacks are well-founded trees. They can inspect and update external
-- state, re-enter g, and branch on its result, but each call must return
-- before its caller resumes. There is no call/cc or divergence here.
-- We prove equality of results and external states in this model only.
-- The proof covers only this callback language. It does not establish
-- correctness of the ST primitives or full contextual equivalence.
inductive Callback (σ : Type) where
  | done
  | step (update : σ → σ) (next : σ → Callback σ)
  | call (nested : Callback σ) (resume : Nat → Callback σ)

variable {σ : Type}

-- Only g can access the private cell. The callback sees σ through step.
def run {m : Type → Type} [Monad m] (g : G m) (step : (σ → σ) → m σ) :
    Callback σ → m Unit
  | .done => pure ()
  | .step update next => do
    let s ← step update
    run g step (next s)
  | .call nested resume => do
    let n ← g (fun _ => run g step nested)
    run g step (resume n)

def g1 : G (StateM (Nat × σ)) :=
  e1 (fun n => modify (fun (_, s) => (n, s))) (fun p => (p.1, p))

def run1 : Callback σ → StateM (Nat × σ) Unit :=
  run g1 (fun u (x, s) => (u s, (x, u s)))

def run2 : Callback σ → StateM σ Unit :=
  run e2 (fun u s => (u s, u s))

-- During a nested call x can fall back to 0. The invariant only needs
-- to hold again when the callback returns.
def Sim (f : StateM (Nat × σ) Unit) (g : StateM σ Unit) : Prop :=
  ∀ x s, ∃ y t, f (x, s) = ((), y, t) ∧ g s = ((), t) ∧ (x = 1 → y = 1)

-- The first callback may leave x arbitrary. The write of 1 before the
-- second callback lets us use the last clause of Sim on its return.
theorem call_sim {f : StateM (Nat × σ) Unit} {g : StateM σ Unit}
    (h : Sim f g) (x : Nat) (s : σ) :
    ∃ t, g1 (fun _ => f) (x, s) = (1, 1, t) ∧ e2 (fun _ => g) s = (1, t) := by
  obtain ⟨_, t, hf, hg, _⟩ := h 0 s
  obtain ⟨y, u, hf', hg', hy⟩ := h 1 t
  have : y = 1 := hy rfl
  subst y
  refine ⟨u, ?_, ?_⟩
  · change (let p := f (1, (f (0, s)).2.2); (p.2.1, p.2)) = _
    rw [hf]
    dsimp only
    rw [hf']
  · change (1, (g (g s).2).2) = _
    rw [hg]
    dsimp only
    rw [hg']

theorem callback_sim (c : Callback σ) : Sim (run1 c) (run2 c) := by
  induction c with
  | done => exact fun x s => ⟨x, s, rfl, rfl, id⟩
  | step update next ih =>
    intro x s
    exact ih (update s) x (update s)
  | call nested resume ih ir =>
    intro x s
    obtain ⟨t, h1, h2⟩ := call_sim ih x s
    obtain ⟨y, u, h3, h4, hy⟩ := ir 1 1 t
    refine ⟨y, u, ?_, ?_, fun _ => hy rfl⟩
    · change (let p := g1 (fun _ => run1 nested) (x, s); run1 (resume p.1) p.2) = _
      rw [h1]
      exact h3
    · change (let p := e2 (fun _ => run2 nested) s; run2 (resume p.1) p.2) = _
      rw [h2]
      exact h4

-- Compare the return value and external state, hiding the private cell.
theorem equiv (c : Callback σ) (x : Nat) (s : σ) :
    let p := g1 (fun _ => run1 c) (x, s)
    (p.1, p.2.2) = e2 (fun _ => run2 c) s := by
  obtain ⟨t, h1, h2⟩ := call_sim (callback_sim c) x s
  rw [h1, h2]

#print axioms equiv

-- Count callback invocations. On the second one, re-enter the same g
-- with a callback that increments the counter twice across the two calls.
def reenter : Callback Nat :=
  .step (· + 1) fun n =>
    if n == 2 then .call (.step (· + 1) (fun _ => .done)) (fun _ => .done)
    else .done

-- The result is 1, the private cell ends at 1, and the counter ends at 4.
example : g1 (fun _ => run1 reenter) (0, 0) = (1, 1, 4) := by rfl
example : e2 (fun _ => run2 reenter) 0 = (1, 4) := by rfl

-- Run the same callback tree against actual ST references.
def test {σ} (g : G (ST σ)) : ST σ (Nat × Nat) := do
  let calls : ST.Ref σ Nat ← ST.mkRef 0
  let step (u : Nat → Nat) : ST σ Nat := do
    calls.modify u
    calls.get
  let result ← g (fun _ => run g step reenter)
  return (result, ← calls.get)

#guard runST (fun _ => do test (← mkE1)) = (1, 4)
#guard runST (fun _ => test e2) = (1, 4)

example : runST (fun _ => do test (← mkE1)) = runST (fun _ => test e2) := by
  native_decide

end Reentry
