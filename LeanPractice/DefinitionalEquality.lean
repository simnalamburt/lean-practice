module

-- Reference: https://leanprover-community.github.io/archive/stream/113488-general/topic/What.20is.20the.20subject.20reduction.20debate.3F.html#274338966

variable {A : Type} {R : A → A → Prop} (x : A) (h : Acc R x)

noncomputable def my_rec : ∀ x : A, Acc R x → Nat := @Acc.rec A R (λ _ _ ↦ Nat) (λ _ _ _ ↦ 1)

-- The rfl example below needs inv to unfold.
set_option linter.defProp false in
def inv {x : A} (h : Acc R x) : Acc R x := Acc.intro x (λ _ h' ↦ Acc.inv h h')
example : inv h = h := rfl -- ok
#reduce my_rec x (inv h) -- Acc.rec _ (inv h)
#reduce my_rec x h -- Acc.rec _ h

-- Failure of transitivity in the elaborator's definitional equality check.
-- These #check commands test elaboration, not kernel acceptance.
#check (rfl : my_rec x (inv h) = 1) -- ok
#check (rfl : inv h = h) -- ok
#check (rfl : my_rec x (inv h) = my_rec x h) -- ok
#check_failure (rfl : my_rec x h = 1) -- fail

-- Lean 4.37.1 rejects both subject reduction examples.
#check_failure @id (my_rec x h = 1) (@id (my_rec x (inv h) = 1) rfl) -- fail
#check_failure @id (my_rec x h = 1) (@id (1 = 1) rfl) -- fail

-- On Lean 4.37.1, rfl alone produces a term the kernel rejects.
-- The first #check above succeeds, but declaring the same proof fails.
/--
error: (kernel) declaration type mismatch, '_private.LeanPractice.DefinitionalEquality.0._example' has type
  ∀ {A : Type} {R : A → A → Prop} (x : A) (h : Acc R x), my_rec x (inv h) = my_rec x (inv h)
but it is expected to have type
  ∀ {A : Type} {R : A → A → Prop} (x : A) (h : Acc R x), my_rec x (inv h) = 1
-/
#guard_msgs in
set_option pp.proofs true in
example : my_rec x (inv h) = 1 := by rfl
