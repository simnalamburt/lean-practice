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

-- 이 정리는 ZFC의 분리 공리꼴 자체를 형식화한 것이 아니다.
-- 분리 공리꼴은 매개변수를 허용하는 집합론의 1차 논리식마다 공리를 하나씩 준다.
-- 여기서는 하나의 명제에서 Lean의 모든 술어 p : α → Prop에 대해
-- a에서 p를 만족하는 원소들을 모은 집합이 ZFSet에 존재함을 보인다.
theorem separation : ∀(p : α → Prop) (a : α), ∃b : α, ∀x, x ∈ b ↔ x ∈ a ∧ p x := by -- a.k.a. specification, comprehension
  intro p a
  use ZFSet.sep p a
  intro x
  exact ZFSet.mem_sep

-- 이 정리는 ZFC의 치환 공리꼴 자체를 형식화한 것이 아니다.
-- 치환 공리꼴은 집합론의 1차 논리식이 a의 각 원소에 유일한 값을 대응시키면
-- 그 값들을 모은 집합이 존재한다고 말한다.
-- 여기서는 ZFSet 전체에 정의된 Lean 함수 f를 받아 a의 상이 집합임을 보인다.
-- Definable₁ f는 몫사상 q : PSet → ZFSet에 대해 q ∘ g = f ∘ q인
-- 함수 g : PSet → PSet을 준다. 이 조건은 f의 그래프가 집합론의
-- 1차 논리식으로 정의될 것을 요구하지 않는다.
theorem replacement : ∀(f : α.{u} → α.{u}) [ZFSet.Definable₁ f] (a : α), ∃b : α, ∀y, y ∈ b ↔ ∃x ∈ a, f x = y := by
  intro f _ a
  use ZFSet.image f a
  intro y
  exact ZFSet.mem_image

-- 함수 대신 이항 관계를 써도 치환 공리꼴과의 차이는 남는다.
-- 각 x ∈ a에 대해 P x y를 만족하는 y가 유일하게 존재한다고만 가정하므로
-- a 밖에서는 P에 아무 조건도 두지 않는다. 다만 P는 Lean의 임의의 이항 관계로,
-- 집합론의 1차 논리식(매개변수 허용)으로 정의되는 관계에 한정되지 않는다.
theorem replacement_rel (P : α.{u} → α.{u} → Prop) (a : α.{u})
    (h : ∀ x ∈ a, ∃! y, P x y) :
    ∃ b : α.{u}, ∀ y, y ∈ b ↔ ∃ x ∈ a, P x y := by
  let f (x : α.{u}) := Classical.epsilon (P x)
  let : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  have hf (x) (hx : x ∈ a) : P x (f x) := Classical.epsilon_spec (h x hx).exists
  obtain ⟨b, hb⟩ := replacement f a
  refine ⟨b, fun y => ?_⟩
  rw [hb]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hf x hx⟩
  · rintro ⟨x, hx, hy⟩
    exact ⟨x, hx, (h x hx).unique (hf x hx) hy⟩

-- 분리 공리꼴과 치환 공리꼴의 구문까지 형식화하려면 Mathlib.ModelTheory를 활용할 수 있다.
-- 예를 들어 ∈을 유일한 비논리 기호로 갖는 언어를 정의하고, FirstOrder.Language.Formula로
-- 각 논리식에 대응하는 공리 문장을 구성한다. 그런 다음 ∈을 ZFSet의 소속 관계로 해석하고
-- Formula.Realize를 이용해 각 공리 문장이 이 구조에서 참임을 증명할 수 있다.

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
#print axioms replacement_rel         -- [propext, Classical.choice, Quot.sound]
#print axioms powerset                -- [propext, Quot.sound]
#print axioms infinity                -- [propext, Quot.sound]
#print axioms choice                  -- [propext, Classical.choice, Quot.sound]
#print axioms choice_without_classes  -- [propext, Classical.choice, Quot.sound]
#print axioms regularity              -- [propext, Classical.choice, Quot.sound]
