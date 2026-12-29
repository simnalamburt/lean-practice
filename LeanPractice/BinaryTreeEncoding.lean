module

import LeanPractice.CantorPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Logic.Equiv.Defs

/-
## Binary trees are bijective to ℕ
-/
inductive FullBinaryTree where
  | nil
  | node (left right: FullBinaryTree)

def treeToNat : FullBinaryTree → ℕ
  | .nil => 0
  | .node left right =>
    let x := treeToNat left
    let y := treeToNat right
    let s := x + y
    x + (s * (s + 1)) / 2 + 1

lemma unpair_lt_succ (n : ℕ) : (cantor_fast_unpair n).1 + (cantor_fast_unpair n).2 < n + 1 := by
  apply Nat.lt_succ_of_le
  nth_rewrite 3 [← cantor_fast_pair_unpair n]
  obtain ⟨x, y⟩ := cantor_fast_unpair n
  calc
    x + y ≤ (x + y) * (x + y + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
      nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (x + y)]
    _ ≤ x + (x + y) * (x + y + 1) / 2 := Nat.le_add_left _ _
    _ = cantor_fast_pair (x, y) := by simp [cantor_fast_pair]

def natToTree (n : ℕ) : FullBinaryTree :=
  match n with
  | 0 => .nil
  | n + 1 =>
    let xy := cantor_fast_unpair n
    .node (natToTree xy.1) (natToTree xy.2)
termination_by n
decreasing_by
  .
    have := unpair_lt_succ n
    linarith
  .
    have := unpair_lt_succ n
    linarith

example : FullBinaryTree ≃ ℕ where
  toFun := treeToNat
  invFun := natToTree
  left_inv t := by
    induction t with
    | nil =>
        rw [treeToNat, natToTree.eq_1]
    | node left right ihLeft ihRight =>
        have hxy :
            cantor_fast_unpair (cantor_fast_pair (treeToNat left, treeToNat right)) =
              (treeToNat left, treeToNat right) :=
          cantor_fast_unpair_pair _
        calc
          natToTree (treeToNat (.node left right))
              = natToTree (cantor_fast_pair (treeToNat left, treeToNat right) + 1) := by
                  simp [treeToNat, cantor_fast_pair]
          _ = .node (natToTree (treeToNat left)) (natToTree (treeToNat right)) := by
                rw [natToTree.eq_2]
                simp [hxy]
          _ = .node left right := by simp [ihLeft, ihRight]

  right_inv n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
        cases n with
        | zero =>
            rw [natToTree.eq_1]
            rfl
        | succ n =>
            rcases hxy : cantor_fast_unpair n with ⟨x, y⟩
            have : x + y < n + 1 := by simpa [hxy] using unpair_lt_succ n
            have hx : x < n + 1 := by linarith
            have hy : y < n + 1 := by linarith
            have ihx : treeToNat (natToTree x) = x := ih x hx
            have ihy : treeToNat (natToTree y) = y := ih y hy
            have hsucc : natToTree (n + 1) = .node (natToTree x) (natToTree y) := by
              rw [natToTree.eq_2]
              simp [hxy]
            have hpair : cantor_fast_pair (x, y) = n := by
              simpa [hxy] using cantor_fast_pair_unpair n
            calc
              treeToNat (natToTree (n + 1))
                  = treeToNat (.node (natToTree x) (natToTree y)) := by rw [hsucc]
              _ = cantor_fast_pair (treeToNat (natToTree x), treeToNat (natToTree y)) + 1 := by
                    simp [treeToNat, cantor_fast_pair]
              _ = cantor_fast_pair (x, y) + 1 := by simp [ihx, ihy]
              _ = n + 1 := by simp [hpair]
