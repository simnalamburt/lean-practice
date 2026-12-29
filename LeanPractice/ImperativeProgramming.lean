module

-- There are multiple ways to do imperative programming in Lean.


-- Simple IO monad example of 0 + 1 + 2 + ... + 99 = 4950
private def ref_practice : IO Unit := do
  let sum ← IO.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  IO.println s!"Hello, {← sum.get}"
#eval ref_practice


-- Simple ST monad example of 0 + 1 + 2 + ... + 99 = 4950
private def st_practice (σ: Type) : ST σ Nat := do
  let sum : ST.Ref σ Nat ← ST.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  return ← sum.get
#guard runST st_practice = 4950


-- Simple StateM monad example of 0 + 1 + 2 + ... + 99 = 4950
private def statem_practice : StateM Nat Nat := do
  for i in [0:100] do
    let current ← get
    set (current + i)
  get
#guard (statem_practice.run 0).1 = 4950


-- Simple Id monad example of 0 + 1 + 2 + ... + 99 = 4950
private def id_practice : Nat := Id.run do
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


-- Proof of e1 always returning 1 is non-trivial
private def ST.id {σ α : Type} (a : α) : ST σ α := do
  return a

private def e1 {σ} (f : Unit → ST σ Unit) : ST σ Nat := do
  let x : ST.Ref σ Nat ← ST.mkRef 0
  f ⟨⟩
  x.set 1
  f ⟨⟩
  let ret ← x.get
  return ret

private def e2 {σ} (f : Unit → ST σ Unit) : ST σ Nat := do
  f ⟨⟩
  f ⟨⟩
  return 1

private def func {σ}  : ST σ Nat := do
  let g := e1
  g λ_ ↦ do let _ := g ST.id; return ⟨⟩

#guard runST @func = 1

example : runST @func = 1 := by
  native_decide
