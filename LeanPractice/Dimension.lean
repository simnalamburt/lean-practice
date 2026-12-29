/-
Reference: https://x.com/simnalamburt/status/2120657691446329739

문제
  ℝ²와 ℝ³가 위상동형이 아님을 증명하라.

증명
  위상동형 f : ℝ² → ℝ³가 있다고 가정하자. 양쪽에서 서로 대응하는 점을 하나씩
  빼면 f의 제한도 위상동형이다. 따라서

      ℝ² ∖ {0}
      ≅ ℝ³ ∖ {f(0)}
      ≅ ℝ³ ∖ {0}      (0 - f(0) 만큼의 평행이동)

  그런데 양쪽의 fundamental group을 계산하면

      π₁(ℝ² ∖ {0}) ≅ ℤ   ⋯(i)
      π₁(ℝ³ ∖ {0}) ≅ 0   ⋯(ii)

  위상동형은 fundamental group을 보존하므로 모순이다.

  i, ii 의 계산과정은 아래와 같다.

  i.  평면을 ℂ로 보자. exp : ℂ → ℂ ∖ {0}은 covering map이고 ℂ가 simply connected이므로
      exp는 universal cover이다. 1을 basepoint로 하는 loop γ를 0에서 시작하도록 lift하면
      끝점은 2πin (n ∈ ℤ)이다. 이 n이 γ가 원점을 몇 번 감았는지 나타내는 winding number다.
      γ의 homotopy class [γ]를 n으로 보내는 대응이 π₁(ℂ ∖ {0}, 1) ≅ ℤ를 준다.

  ii. ℝ³를 ℂ × ℝ로 보자. 원점에서 위로 뻗은 closed ray를 뺀 영역과 아래로 뻗은
      closed ray를 뺀 영역을 각각 U, V라 하자. U ∪ V = ℝ³ ∖ {0}이다.
      U에서는 모든 점을 (0, −1)로, V에서는 (0, 1)로 직선을 따라 수축할 수 있다.
      따라서 U와 V는 모두 contractible이고, 특히 simply connected이다.
      U ∩ V = (ℂ ∖ {0}) × ℝ은 path connected이다.

      이제 U ∪ V의 모든 loop가 null-homotopic임을 보이자. U ∩ V에 basepoint b를 잡고
      각 점 x까지 path pₓ를 고른다. x가 U에 속하면 U 안에서, V에 속하면 V 안에서
      고르되, 둘 다에 속하면 U ∩ V 안에서 고른다.

      x에서 y로 가는 path q가 U 또는 V 안에 들어 있다고 하자. pₓ 뒤에 q를 이은
      path와 pᵧ는 같은 simply connected open set 안에 있으므로 양 끝점을 고정한 채
      서로 변형할 수 있다. 즉 두 path는 homotopic rel endpoints이고 [pₓ] · [q] = [pᵧ]이다.
      임의의 path도 이런 조각으로 유한 분할할 수 있으므로 같은 등식이 성립한다.
      q가 loop이면 x = y이므로 [pₓ]를 소거하면 [q]는 identity가 된다.
-/

module

public import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Subpath
import Mathlib.Topology.Instances.ZMultiples

open Set unitInterval Path.Homotopic

namespace Dimension
open Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X]

/- 1. 두 open set으로 덮인 공간이 simply connected일 조건

이 절에서 X는 임의의 위상공간이다. 아래 세 정리를 차례로 증명한다.
  sameClass            한 영역 안에서 두 path의 homotopy class를 비교한다.
  twoOpen              path를 분할해 이 비교를 공간 전체로 확장한다.
  unionSimplyConnected 이 결과를 부분집합의 합집합에 적용한다.

Lean 표기와 의미
  Path x y    x에서 y로 가는 path. 양 끝점이 타입에 들어 있다.
  mk p        [p], 즉 p의 homotopy class relative to the endpoints
  p.trans q   path concatenation. p를 먼저 따라가고 이어서 q를 따라간다.
  p.symm      reverse path. p를 거꾸로 따라간다.
-/

-- S가 simply connected이면 S 안에서 양 끝점이 같은 두 path는 X에서도 [p] = [q]를 만족한다.
private theorem sameClass {S : Set X} (hs : IsSimplyConnected S) {x y : X}
    (p q : Path x y) (hp : range p ⊆ S) (hq : range q ⊆ S) : mk p = mk q := by
  -- p의 양 끝점도 S에 속하므로 x와 y를 S의 점으로 볼 수 있다.
  have hx : x ∈ S := hp ⟨0, p.source⟩
  have hy : y ∈ S := hp ⟨1, p.target⟩

  -- 각 r(t)에 r(t) ∈ S라는 증명을 붙여 path r의 codomain을 X에서 S로 좁힌다.
  let lift (r : Path x y) (hr : range r ⊆ S) : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
    { toFun t := ⟨r t, hr (mem_range_self t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }

  -- S 안에서 얻은 homotopy에 inclusion map S → X를 합성하면 X 안의 homotopy가 된다.
  have := hs.simplyConnectedSpace
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
      ⟨Subtype.val, continuous_subtypeVal⟩)

-- 두 simply connected open set이 X를 덮고 그 교집합이 path connected이면 X는 simply connected이다.
-- 두 집합을 U true와 U false로 쓰면 어느 쪽에서든 같은 논증을 U i로 쓸 수 있다.
private theorem twoOpen (U : Bool → Set X) (ho : ∀ i, IsOpen (U i))
    (hs : ∀ i, IsSimplyConnected (U i)) (hc : U true ∪ U false = univ)
    (hi : IsPathConnected (U true ∩ U false)) : SimplyConnectedSpace X := by
  -- 교집합에 basepoint b를 잡는다. x를 포함하는 모든 U i 안에 path pₓ가 들어가야
  -- 나중에 어느 쪽에서 x에 도달하더라도 같은 pₓ와 비교할 수 있다.
  obtain ⟨b, hb⟩ := hi.nonempty
  have pick (x : X) : ∃ p : Path b x, ∀ i, x ∈ U i → range p ⊆ U i := by
    by_cases ht : x ∈ U true
    · by_cases hf : x ∈ U false
      -- x가 두 집합에 모두 속하면 교집합이 path connected라는 가정 hi를 쓴다.
      · obtain ⟨p, hp⟩ := hi.joinedIn b hb x ⟨ht, hf⟩
        refine ⟨p, ?_⟩
        rintro (_ | _) _ _ ⟨t, rfl⟩
        · exact (hp t).2
        · exact (hp t).1
      -- U true에만 속하면 그 안에서 b와 x를 잇는다.
      obtain ⟨p, hp⟩ := (hs true).isPathConnected.joinedIn b hb.1 x ht
      exact ⟨p, by rintro (_ | _) h; exact (hf h).elim; exact range_subset_iff.mpr hp⟩
    -- U true에 속하지 않으면 U true ∪ U false = X이므로 U false에 속한다.
    have hf : x ∈ U false := Or.resolve_left (show x ∈ U true ∪ U false by simp [hc]) ht
    obtain ⟨p, hp⟩ := (hs false).isPathConnected.joinedIn b hb.2 x hf
    exact ⟨p, by rintro (_ | _) h; exact range_subset_iff.mpr hp; exact (ht h).elim⟩

  -- 각 x에 대해 path p x를 하나씩 고른다. hp는 이 path가 어디에 놓이는지 알려 준다.
  choose p hp using pick

  -- q가 U i 안에 있으면 양 끝점 x, y도 U i에 속한다. 따라서 pₓ 뒤에 q를 이은
  -- path와 pᵧ는 모두 U i 안에서 b와 y를 잇는다. sameClass로 둘을 비교한다.
  have step {x y : X} (q : Path x y) (i : Bool) (h : range q ⊆ U i) :
      (mk (p x)).trans (mk q) = mk (p y) := by
    rw [← mk_trans]
    apply sameClass (hs i)
    · rw [Path.trans_range]
      exact union_subset (hp x i (h ⟨0, q.source⟩)) h
    · exact hp y i (h ⟨1, q.target⟩)

  -- 임의의 path를 각 조각이 한 U i에 들어가도록 유한 분할하고 step을 반복한다.
  have allPaths {x y : X} (q : Path x y) : (mk (p x)).trans (mk q) = mk (p y) := by
    -- q⁻¹(U i)가 [0, 1]의 open cover를 이룬다. 분할점 0 = t₀ ≤ … ≤ t_N = 1을 잡아
    -- 각 구간에서 q([tₖ, tₖ₊₁]) ⊆ U i인 i가 있도록 한다. 이후의 분할점은 모두 1이다.
    obtain ⟨t, h0, hm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (ho i).preimage q.continuous) (by
        intro t _
        apply mem_iUnion.mpr
        rcases (show q t ∈ U true ∪ U false by simp [hc]) with h | h
        · exact ⟨true, h⟩
        · exact ⟨false, h⟩)

    -- qₙ을 시간 0부터 tₙ까지의 subpath라 하자. 귀납법으로 [pₓ] · [qₙ] = [pᵧ]를 보인다.
    -- 여기서 x = q(0), y = q(tₙ)이다.
    have aux (n : ℕ) : (mk (p (q 0))).trans (mk (q.subpath 0 (t n))) = mk (p (q (t n))) := by
      induction n with
      -- 아직 움직이지 않았으므로 constant path를 이은 것과 같다.
      | zero => rw [h0, Path.subpath_self, mk_refl, Path.Homotopic.Quotient.trans_refl]
      | succ n ih =>
        -- tₙ에서 path를 둘로 나눈다. 앞부분에는 귀납 가정 ih를, 마지막 조각에는
        -- 그 조각을 포함하는 U i를 찾아 step을 적용한다.
        obtain ⟨i, hi⟩ := ht n
        rw [← mk_subpath_trans_mk_subpath q 0 (t n), ← Path.Homotopic.Quotient.trans_assoc, ih]
        apply step _ i
        rw [Path.range_subpath_of_le _ _ _ (hm (Nat.le_succ n))]
        exact image_subset_iff.mpr hi

    -- t_N = 1이므로 이제 전체 path에 대한 등식을 얻었다.
    have h := aux N
    rw [hN N le_rfl, Path.subpath_zero_one] at h
    -- Lean에서 q.subpath 0 1의 양 끝점은 q 0, q 1로 표기된다. q.cast에 사용한
    -- 등식 q 0 = x, q 1 = y를 풀어 원래의 Path x y로 돌아간다.
    suffices ∀ (a c : X) (ha : a = x) (hc : c = y),
        (mk (p a)).trans (mk (q.cast ha hc)) = mk (p c) →
        (mk (p x)).trans (mk q) = mk (p y) from this _ _ _ _ h
    rintro _ _ rfl rfl h'
    exact h'

  -- X가 path connected이고 모든 loop가 null-homotopic이면 X는 simply connected이다.
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨?_, fun x q => ?_⟩
  -- 두 영역이 각각 path connected이고 공통점 b가 있으므로 합집합도 path connected이다.
  · rw [pathConnectedSpace_iff_univ, ← hc]
    exact (hs true).isPathConnected.union (hs false).isPathConnected hi.nonempty
  -- loop q에 대해 [pₓ] · [q] = [pₓ]이다. 양변 왼쪽에 reverse path의 class [pₓ]⁻¹을 곱하면
  -- [q]만 왼쪽에 남고 오른쪽에는 x에서의 constant loop의 homotopy class가 남는다.
  · apply Path.Homotopic.Quotient.eq.mp
    have h := congrArg (fun r => (mk (p x)).symm.trans r) (allPaths q)
    simpa [← Path.Homotopic.Quotient.trans_assoc] using h

-- A와 B가 주변 공간 X 전체를 덮지 않을 수도 있다. A ∪ B 자체를 공간으로 삼아
-- twoOpen을 적용하면 A ∪ B가 simply connected임을 얻는다.
private theorem unionSimplyConnected {A B : Set X} (ha : IsOpen A) (hb : IsOpen B)
    (sa : IsSimplyConnected A) (sb : IsSimplyConnected B)
    (hi : IsPathConnected (A ∩ B)) : IsSimplyConnected (A ∪ B) := by
  -- v는 inclusion map A ∪ B → X이다. S ⊆ A ∪ B이면 v(v⁻¹(S)) = S이다.
  let v : (A ∪ B : Set X) → X := Subtype.val
  have eq (S : Set X) (h : S ⊆ A ∪ B) : v '' (v ⁻¹' S) = S :=
    (Subtype.image_preimage_val _ _).trans (inter_eq_right.mpr h)

  -- subspace A ∪ B 안의 두 집합 v⁻¹(A), v⁻¹(B)에 대해 네 조건을 확인한다.
  apply twoOpen (fun i => v ⁻¹' (if i then A else B))
  -- ① v가 continuous이므로 open set의 preimage도 open이다.
  · rintro (_ | _)
    · exact hb.preimage continuous_subtypeVal
    · exact ha.preimage continuous_subtypeVal
  -- ② v가 embedding이므로 각 집합이 simply connected인지는 원래의 A, B에서 확인할 수 있다.
  · intro i
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    cases i
    · simpa [v, Subtype.image_preimage_val, inter_eq_right.mpr subset_union_right] using sb
    · simpa [v, Subtype.image_preimage_val, inter_eq_right.mpr subset_union_left] using sa
  -- ③ A ∪ B의 모든 점은 두 집합 중 적어도 하나에 속한다.
  · exact eq_univ_of_forall fun x => x.property
  -- ④ v⁻¹(A) ∩ v⁻¹(B) = v⁻¹(A ∩ B)이므로 A ∩ B가 path connected라는 가정 hi를 쓸 수 있다.
  · change IsPathConnected (v ⁻¹' A ∩ v ⁻¹' B)
    rw [← preimage_inter, Topology.IsInducing.subtypeVal.isPathConnected_iff,
      eq _ (inter_subset_left.trans subset_union_left)]
    exact hi

/- 2. ℝ³ ∖ {0}의 fundamental group은 trivial하다. -/

-- 점을 (z, t) ∈ ℂ × ℝ로 쓴다. z ≠ 0이면 수직축 밖이므로 항상 남긴다.
-- 수직축 위에서는 c와 t의 부호가 같은 점만 남긴다. 따라서 앞의 증명에서
-- 위쪽 ray를 지운 U는 slit (-1), 아래쪽 ray를 지운 V는 slit 1이다.
private def slit (c : ℝ) : Set (ℂ × ℝ) := {p | p.1 ≠ 0 ∨ 0 < c * p.2}

-- z ≠ 0과 c·t > 0은 각각 open set을 정의하므로 둘의 합집합도 open이다.
private theorem slitOpen (c : ℝ) : IsOpen (slit c) :=
  (isOpen_ne_fun continuous_fst continuous_const).union
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))

-- (0, c)에서 영역의 각 점까지 선분 전체가 영역 안에 놓임을 보인다.
-- 이런 집합을 star-shaped set이라 한다. Lean의 StarConvex는 그 중심까지 명시한다.
private theorem slitSimplyConnected {c : ℝ} (hc : c ≠ 0) : IsSimplyConnected (slit c) := by
  have h : StarConvex ℝ (0, c) (slit c) := by
    -- 선분 위의 점을 a(0, c) + b(z, t)로 쓴다. 여기서 a, b ≥ 0이고 a + b = 1이다.
    intro p hp a b ha hb hab
    change a • (0 : ℂ) + b • p.1 ≠ 0 ∨ 0 < c * (a * c + b * p.2)
    rw [smul_zero, zero_add]
    -- b = 0이면 중심 자체이고, c² > 0이므로 영역 안에 있다.
    by_cases h : b = 0
    · subst b
      simp [show a = 1 by simpa using hab, mul_self_pos.mpr hc]
    -- 이제 b > 0이다. z ≠ 0이면 bz ≠ 0이고, ct > 0이면 새 높이에도
    -- c(ac + bt) = ac² + bct > 0이 성립한다.
    rcases hp with hz | ht
    · exact Or.inl (smul_ne_zero h hz)
    · right
      rw [mul_add, mul_left_comm c a, mul_left_comm c b]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha (mul_self_pos.mpr hc).le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm h)) ht)
  -- 중심을 향해 직선을 따라 수축할 수 있으므로 contractible이고 따라서 simply connected이다.
  have := h.contractibleSpace ⟨(0, c), Or.inr (mul_self_pos.mpr hc)⟩
  exact inferInstanceAs (SimplyConnectedSpace (slit c))

-- 두 영역을 합쳐 ℝ³ ∖ {0}이 simply connected임을 보인다.
private theorem puncturedSpace : SimplyConnectedSpace {p : ℂ × ℝ // p ≠ 0} := by
  -- 수직축 위에서도 높이가 0이 아니면 두 영역 중 하나에는 속한다.
  have cover : slit 1 ∪ slit (-1) = {p | p ≠ 0} := by
    ext ⟨z, t⟩
    simp [slit, Prod.mk_eq_zero]
    grind
  -- 두 영역에 동시에 속하려면 수직축 밖에 있어야 한다.
  have overlap : slit 1 ∩ slit (-1) = ({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℝ) := by
    ext ⟨z, t⟩
    simp [slit]
    grind

  -- unionSimplyConnected를 적용하면 교집합이 path connected인지 확인하는 일만 남는다.
  change IsSimplyConnected {p : ℂ × ℝ | p ≠ 0}
  rw [← cover]
  apply unionSimplyConnected (slitOpen _) (slitOpen _) (slitSimplyConnected one_ne_zero)
    (slitSimplyConnected (by norm_num))
  -- ℂ ∖ {0}은 ℂ의 continuous image인 exp(ℂ)이므로 path connected이다. ℝ과의 곱도 마찬가지다.
  rw [overlap, ← Complex.range_exp]
  exact (isPathConnected_range Complex.continuous_exp).prod isPathConnected_univ

/- 3. ℝ² ∖ {0}의 fundamental group은 ℤ와 isomorphic하다. -/

-- basepoint는 1이다. ≃*는 group isomorphism을 뜻한다. Multiplicative ℤ는 정수의 덧셈을
-- fundamental group의 곱셈 표기에 맞춰 쓴 것이다.
private noncomputable def puncturedPlane :
    FundamentalGroup {z : ℂ // z ≠ 0} ⟨1, one_ne_zero⟩ ≃* Multiplicative ℤ :=
  -- exp(0) = 1이므로 basepoint 1의 lift로 0을 고른다. fundamentalGroupEquiv는
  -- fundamental group을 exp의 period group (2πi)ℤ의 opposite group과 동일시한다.
  (Complex.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv
    (x := ⟨1, one_ne_zero⟩) ⟨0, Subtype.ext Complex.exp_zero⟩).trans
      -- (2πi)ℤ는 abelian이므로 연산 순서를 뒤집어도 같다. 이어서 2πin을 n으로 보낸다.
      -- 이 대응이 isomorphism이려면 2πi ≠ 0임을 확인해야 한다.
      (MulOpposite.opMulEquiv.symm.trans
        (AddSubgroup.zmultiplesEquivInt (by
          exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)).toMultiplicative)

end Dimension

-- 마지막 단계. 위상동형을 가정하면 π₁(ℝ² ∖ {0})이 trivial해져 ℤ ≅ 0이라는 모순이 생긴다.
public theorem real_plane_not_homeomorphic_real_space :
    ¬ Nonempty ((ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ)) := by
  rintro ⟨f⟩
  -- ℝ²를 ℂ로, ℝ³의 첫 두 좌표도 ℂ로 묶어 g : ℂ ≃ₜ ℂ × ℝ을 얻는다.
  let e := Complex.equivRealProdCLM.toHomeomorph
  let g := (e.trans f).trans ((Homeomorph.prodAssoc ℝ ℝ ℝ).symm.trans
    (e.symm.prodCongr (Homeomorph.refl ℝ)))
  -- 평행이동으로 원점이 원점에 대응하게 만든 뒤 양쪽에서 원점을 뺀다.
  let h := g.trans (Homeomorph.subRight (g 0))
  have h0 : h 0 = 0 := sub_self _
  -- h가 injective이고 h(0) = 0이므로 z ≠ 0과 h(z) ≠ 0은 동치다. 양쪽에서 원점을 뺄 수 있다.
  let punctured : {z : ℂ // z ≠ 0} ≃ₜ {p : ℂ × ℝ // p ≠ 0} :=
    h.subtype (fun z => by rw [← h0, h.injective.ne_iff])

  -- ℝ³ ∖ {0}이 simply connected이므로 이와 위상동형인 ℝ² ∖ {0}도 simply connected이다.
  have := Dimension.puncturedSpace
  have := punctured.toHomotopyEquiv.simplyConnectedSpace

  -- simply connected space의 fundamental group에서는 모든 원소가 같다(Subsingleton).
  -- 그런데 puncturedPlane.symm은 ℤ에서 이 군으로 가는 injective map이므로 결국 1 = 0이 된다.
  have := Dimension.puncturedPlane.symm.injective.subsingleton
  have : Subsingleton ℤ := (Multiplicative.ofAdd (α := ℤ)).injective.subsingleton
  exact one_ne_zero (Subsingleton.elim (1 : ℤ) 0)
