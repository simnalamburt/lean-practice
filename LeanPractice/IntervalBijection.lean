-- Question: Is there a continuous bijective function $f : [0,1) → (0,1)$
--
-- Answer: No, there is not.
--
-- A continuous bijective function on an interval must be strictly monotone.
-- SO, f(0) should be either the minimum or the maximum.
-- Since there's no minimum or maximum in (0, 1), contradiction.
-- Thus, there's no f
--
-- Reference: https://x.com/sonukg4india/status/2110318823907963372

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Topology.Order.IntermediateValue

open Set

public theorem no_continuous_bijection_Ico_Ioo :
    ¬ ∃ f : Ico (0 : ℝ) 1 → Ioo (0 : ℝ) 1,
      Continuous f ∧ Function.Bijective f := by
  rintro ⟨f, hf, hinj, hsurj⟩
  let z : Ico (0 : ℝ) 1 := ⟨0, le_rfl, zero_lt_one⟩
  let : Inhabited (Ico (0 : ℝ) 1) := ⟨z⟩
  rcases hf.strictMono_of_inj hinj with hmono | hanti
  · -- 단조증가: f(0)보다 작은 값의 원상을 잡으면 모순
    obtain ⟨y, hy⟩ := exists_lt (f z)
    obtain ⟨x, hx⟩ := hsurj y
    have hzx : z ≤ x := x.property.1
    have hle : f z ≤ y := hx ▸ hmono.monotone hzx
    exact (not_lt_of_ge hle) hy
  · -- 단조감소: f(0)보다 큰 값의 원상을 잡으면 모순
    obtain ⟨y, hy⟩ := exists_gt (f z)
    obtain ⟨x, hx⟩ := hsurj y
    have hzx : z ≤ x := x.property.1
    have hle : y ≤ f z := hx ▸ hanti.antitone hzx
    exact (not_lt_of_ge hle) hy
