-- Simple IO.mkRef example of 0 + 1 + 2 + ... + 99 = 4950
private def ref_practice : IO Unit := do
  let sum ← IO.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  IO.println s!"Hello, {← sum.get}"
#eval ref_practice


-- Simple ST.mkRef example of 0 + 1 + 2 + ... + 99 = 4950
private def st_practice {σ} : ST σ Nat := do
  let sum : ST.Ref σ Nat ← ST.mkRef 0
  for i in [0:100] do
    let current ← sum.get
    sum.set (current + i)
  return ← sum.get
#guard runST (@st_practice) = 4950


-- Simple proof that uses ST.mkRef
private def st_proof_practice {σ} : ST σ Nat := do
  let sum : ST.Ref σ Nat ← ST.mkRef 0
  return ← sum.get
#guard runST @st_proof_practice = 0

-- ST reference primitives are opaque, so these closed examples use compiled evaluation.
example : runST @st_proof_practice = 0 := by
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
