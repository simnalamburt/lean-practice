module

import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Class

abbrev α.{u} := ZFSet.{u}

theorem extensionality : ∀x y : α, (∀z, z ∈ x ↔ z ∈ y) → x = y := by
  intro x y
  exact ZFSet.ext

theorem null_set : ∃a : α, ∀x, x ∉ a := by
  use ZFSet.empty
  exact ZFSet.notMem_empty

theorem pairing : ∀x y, ∃a : α, ∀z, z ∈ a ↔ z = x ∨ z = y := by
  intro x y
  use {x, y}
  intro z
  exact ZFSet.mem_pair

theorem union : ∀x : α, ∃y : α, ∀u, u ∈ y ↔ ∃z ∈ x, u ∈ z := by
  intro x
  use ZFSet.sUnion x
  intro y
  exact ZFSet.mem_sUnion

-- TODO: p 의 타입이 α → Prop 로 잘못 정의되어있음 (Lean의 메타씨오리를 활용한 술어), preds 인 α로 정의를 바꿔야함 (ZFC 내의 술어)
theorem separation : ∀(p : α → Prop) (a : α), ∃b : α, ∀x, x ∈ b ↔ x ∈ a ∧ p x := by -- a.k.a. specification, comprehension
  intro p a
  use ZFSet.sep p a
  intro x
  exact ZFSet.mem_sep

-- TODO: f 가 α → α 로 잘못 정의되어있음 (Lean의 메타씨오리를 활용한 함수), funs 인 α로 정의를 바꿔야함 (ZFC 내의 함수)
theorem replacement : ∀(f : α.{u} → α.{u}) [ZFSet.Definable₁ f] (a : α), ∃b : α, ∀y, y ∈ b ↔ ∃x ∈ a, f x = y := by
  intro f _ a
  use ZFSet.image f a
  intro y
  exact ZFSet.mem_image

theorem powerset : ∀x, ∃y : α, ∀z, z ∈ y ↔ z ⊆ x := by
  intro x
  use ZFSet.powerset x
  intro z
  exact ZFSet.mem_powerset

theorem infinity : ∃x : α, ∅ ∈ x ∧ ∀y ∈ x, y ∪ {y} ∈ x := by
  use ZFSet.omega
  constructor
  ·
    exact ZFSet.omega_zero
  ·
    intro y
    have succ : y ∪ {y} = insert y y := by aesop
    rw [succ]
    exact ZFSet.omega_succ

-- 함수 적용 연산자 ′는 ZFClass를 반환하므로 클래스 소속 관계 ᶜ∈를 사용한다.
open scoped ZFClass in
theorem choice : ∀x : α, ∅ ∉ x → ∃f : α, ZFSet.IsFunc x (ZFSet.sUnion x) f ∧ ∀a ∈ x, f ′ a ᶜ∈ a := by
  intro x h
  refine ⟨ZFSet.choice x, ZFSet.choice_isFunc x h, ?_⟩
  intro a ha
  exact ZFSet.choice_cmem x h a ha

-- ZFSet만으로도 f(a) ∈ a를 표현할 수 있다. IsFunc가 (a, b) ∈ f인 b의 유일성을 보장한다.
theorem choice_without_classes : ∀ x : α, ∅ ∉ x →
    ∃ f : α, ZFSet.IsFunc x (ZFSet.sUnion x) f ∧
      ∀ a ∈ x, ∃ b ∈ a, ZFSet.pair a b ∈ f := by
  intro x h
  let pick (a : α) := Classical.epsilon fun b : α => b ∈ a
  have hp : ∀ a ∈ x, pick a ∈ a := by
    intro a ha
    rcases ZFSet.eq_empty_or_nonempty a with rfl | hn
    · exact (h ha).elim
    · exact Classical.epsilon_spec hn
  let : ZFSet.Definable₁ pick := Classical.allZFSetDefinable _
  refine ⟨ZFSet.map pick x, ZFSet.map_isFunc.mpr ?_, ?_⟩
  · exact fun a ha => ZFSet.mem_sUnion.mpr ⟨a, ha, hp a ha⟩
  · exact fun a ha => ⟨pick a, hp a ha, ZFSet.mem_map.mpr ⟨a, ha, rfl⟩⟩

theorem regularity : ∀x : α, x ≠ ∅ → ∃y ∈ x, x ∩ y = ∅ := ZFSet.regularity

#print axioms extensionality          -- [propext, Quot.sound]
#print axioms null_set                -- [propext, Quot.sound]
#print axioms pairing                 -- [propext, Quot.sound]
#print axioms union                   -- [propext, Quot.sound]
#print axioms separation              -- [propext, Quot.sound]
#print axioms replacement             -- [propext, Quot.sound]
#print axioms powerset                -- [propext, Quot.sound]
#print axioms infinity                -- [propext, Quot.sound]
#print axioms choice                  -- [propext, Classical.choice, Quot.sound]
#print axioms choice_without_classes  -- [propext, Classical.choice, Quot.sound]
#print axioms regularity              -- [propext, Classical.choice, Quot.sound]
