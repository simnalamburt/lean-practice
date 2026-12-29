module

/-
## Prove termination of Ackermann function
-/
private def ackermann (m n : Nat) : Nat :=
  match m, n with
  | 0, n => n + 1
  | m + 1, 0 => ackermann m 1
  | m + 1, n + 1 => ackermann m (ackermann (m + 1) n)

-- NOTE: Since for natural numbers 0 - 1 = 0, n - 1 < n is simply not true.
-- Therefore, if you define ackermann function as below, Lean cannot
-- automatically prove termination.
/-- Could not find a decreasing measure. -/
#guard_msgs (substring := true) in
private def ackermann0 (m n : Nat) : Nat :=
  match m, n with
  | 0, n => n + 1
  | m, 0 => ackermann0 (m - 1) 1
  | m, n => ackermann0 (m - 1) (ackermann0 m (n - 1))
