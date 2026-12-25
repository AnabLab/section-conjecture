import SectionConjecture.Standard.LangSerreKummer.Transport
import SectionConjecture.Standard.LangSerreKummer.Product
import SectionConjecture.AbelianVarieties.Subvariety.Component

/-! # Independent differences generate a generic point -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SAV
open scoped MonObj

namespace SectionConjecture.Standard.KummerImage

noncomputable section

variable {k M N : Type} [Field k] [Field M] [Field N] [Algebra k M] [Algebra k N]
    {A : AbVar k}

private abbrev square (A : AbVar k) : Over (Spec (.of k)) :=
  Over.mk (pullback.fst A.sch.hom A.sch.hom ≫ A.sch.hom)

private def π₁ (A : AbVar k) : square A ⟶ A.sch :=
  Over.homMk (pullback.fst A.sch.hom A.sch.hom) rfl

private def π₂ (A : AbVar k) : square A ⟶ A.sch :=
  Over.homMk (pullback.snd A.sch.hom A.sch.hom) pullback.condition.symm

private def diff (A : AbVar k) : pullback A.sch.hom A.sch.hom ⟶ A.sch.left :=
  (π₁ A / π₂ A).left

private def pair (a b : A.Point M) : spec k M ⟶ square A :=
  Over.homMk (pullback.lift (Additive.toMul a).left (Additive.toMul b).left
    ((Additive.toMul a).w.trans (Additive.toMul b).w.symm)) (by
      change _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc, Over.w])

private theorem pair_fst (a b : A.Point M) : pair a b ≫ π₁ A = Additive.toMul a := by
  ext1
  exact pullback.lift_fst _ _ _

private theorem pair_snd (a b : A.Point M) : pair a b ≫ π₂ A = Additive.toMul b := by
  ext1
  exact pullback.lift_snd _ _ _

private theorem diff_pair (a b : A.Point M) :
    diff A ((pair a b).left (default : PrimeSpectrum M)) = AV.image (a - b) := by
  change (pair a b ≫ (π₁ A / π₂ A)).left _ = _
  rw [GrpObj.comp_div, pair_fst, pair_snd]
  rfl

private def squareMap (y : A.Point M) :
    pullback (spec k M).hom (spec k M).hom ⟶ pullback A.sch.hom A.sch.hom :=
  pullback.map _ _ _ _ (Additive.toMul y).left (Additive.toMul y).left (𝟙 _)
    ((Category.comp_id _).trans (Additive.toMul y).w.symm)
    ((Category.comp_id _).trans (Additive.toMul y).w.symm)

private theorem pair_map (y : A.Point M) (i j : M →ₐ[k] N) :
    specPair i j ≫ squareMap y = (pair (A.map i y) (A.map j y)).left := by
  apply pullback.hom_ext
  · rw [Category.assoc]
    unfold squareMap
    rw [pullback.map, pullback.lift_fst, specPair_fst_assoc]
    exact (congrArg Over.Hom.left (pair_fst (A.map i y) (A.map j y))).symm
  · rw [Category.assoc]
    unfold squareMap
    rw [pullback.map, pullback.lift_snd, specPair_snd_assoc]
    exact (congrArg Over.Hom.left (pair_snd (A.map i y) (A.map j y))).symm

/-- Over an algebraically closed field, differences of two independent copies
of a point specialize to all differences of its specializations. -/
private theorem diff_specializes (y : A.Point M) {i j : M →ₐ[k] N}
    (hij : IsGenericPoint (specPair i j (IsLocalRing.closedPoint N)) Set.univ)
    {F : Type} [Field F] [Algebra k F] (a b : A.Point F)
    (ha : AV.image y ⤳ AV.image a) (hb : AV.image y ⤳ AV.image b) :
    AV.image (A.map i y - A.map j y) ⤳ AV.image (a - b) := by
  let z := (pair a b).left (default : PrimeSpectrum F)
  have hz₁ : pullback.fst A.sch.hom A.sch.hom z = AV.image a := by
    change (pair a b ≫ π₁ A).left _ = _
    rw [pair_fst]
    rfl
  have hz₂ : pullback.snd A.sch.hom A.sch.hom z = AV.image b := by
    change (pair a b ≫ π₂ A).left _ = _
    rw [pair_snd]
    rfl
  obtain ⟨z', hz, hx, hy⟩ := exists_generalization_pair A.sch.hom A.sch.hom
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) z (AV.image y) (AV.image y)
    (by rwa [hz₁]) (by rwa [hz₂])
  obtain ⟨p, rfl⟩ : z' ∈ Set.range (squareMap y) := by
    rw [squareMap, Scheme.Pullback.range_map]
    exact ⟨⟨(default : PrimeSpectrum M), hx.symm⟩, ⟨(default : PrimeSpectrum M), hy.symm⟩⟩
  have hh : specPair i j (default : PrimeSpectrum N) ⤳ p := by
    rw [Subsingleton.elim (default : PrimeSpectrum N) (IsLocalRing.closedPoint N)]
    exact hij.specializes (Set.mem_univ _)
  have hs := (hh.map (squareMap y).continuous).trans hz
  change (specPair i j ≫ squareMap y) (default : PrimeSpectrum N) ⤳ z at hs
  rw [pair_map] at hs
  rw [← diff_pair, ← diff_pair]
  exact hs.map (diff A).continuous

/-- A finitely generated field suffices for the generic difference. Its Kummer
translations remain in the Kummer image of the original point. -/
theorem exists_difference [IsAlgClosed k] {L : Type} [Field L] [Algebra k L] (P : A.Point L)
    (hM : (⊤ : IntermediateField k M).FG) (y : A.Point M) (h : Covers P y) :
    ∃ (N : Type) (_ : Field N) (_ : Algebra k N),
      (⊤ : IntermediateField k N).FG ∧ ∃ w : A.Point N, Covers P w ∧
        ∀ (F : Type) [Field F] [Algebra k F] (a b : A.Point F),
          AV.image y ⤳ AV.image a → AV.image y ⤳ AV.image b → AV.image w ⤳ AV.image (a - b) := by
  obtain ⟨N, _, _, hN, i, j, hij⟩ := exists_generic_pair hM
  exact ⟨N, _, _, hN, _, (h.map i).sub (h.map j), fun _ _ _ a b ↦ diff_specializes y hij a b⟩

end
end SectionConjecture.Standard.KummerImage

namespace SectionConjecture.Standard.KummerImage

open AV TopologicalSpace

/-- A nondegenerate point has Kummer image containing the Kummer image of a generic point.
The closure of a maximal candidate is a subgroup. Nondegeneracy forces full dimension. -/
theorem exists_generic {k L : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Field L] [Algebra k L] (hL : (⊤ : IntermediateField k L).FG) {A : AbVar k}
    (P : A.Point L)
    (hP : ∀ (B : AV.Subvariety A) (x : A.Point k),
      AV.image (P - A.map (Algebra.ofId k L) x) ∈ B.carrier → A.dim ≤ B.dim) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M), (⊤ : IntermediateField k M).FG ∧
      ∃ y : A.Point M, Covers P y ∧ IsGenericPoint (AV.image y) Set.univ := by
  obtain ⟨x, hx⟩ := AV.exists_point_of_nonempty (G := A) (U := closure {AV.image P})
    ⟨AV.image P, subset_closure (Set.mem_singleton _)⟩ isClosed_closure.isLocallyClosed
  have hxP : AV.image P ⤳ AV.image x := specializes_iff_mem_closure.mpr hx
  let q := AV.image (P - A.map (Algebra.ofId k L) x)
  let zeroPoint := AV.image (0 : A.Point k)
  let candidates : Set A.sch.left := {z |
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M), (⊤ : IntermediateField k M).FG ∧
      ∃ y : A.Point M, Covers P y ∧ AV.image y = z ∧ z ⤳ zeroPoint ∧ z ⤳ q}
  have hnonempty : candidates.Nonempty := by
    obtain ⟨M, _, _, hM, y, hy, h⟩ := exists_difference P hL P (Covers.refl P)
    refine ⟨AV.image y, M, inferInstance, inferInstance, hM, y, hy, rfl, ?_, ?_⟩
    · simpa only [sub_self] using h k x x hxP hxP
    · exact h L P (A.map (Algebra.ofId k L) x) specializes_rfl
        (by rwa [AV.image_map])
  let Z (z : A.sch.left) : IrreducibleCloseds A.sch.left :=
    ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  let rank (z : A.sch.left) : ℕ := (Order.height (Z z)).toNat
  obtain ⟨d, hd⟩ : ∃ d : ℕ, topologicalKrullDim A.sch.left = d :=
    ⟨_, A.toTC.finrank_tangentSpace_eq_dim.symm⟩
  have hbound (z : A.sch.left) : Order.height (Z z) ≤ (d : ℕ∞) :=
    WithBot.coe_le_coe.mp ((Order.height_le_krullDim (Z z)).trans (le_of_eq hd))
  have hfinite : (rank '' candidates).Finite := by
    refine (Set.finite_le_nat d).subset ?_
    rintro _ ⟨z, _, rfl⟩
    exact ENat.toNat_le_of_le_natCast (hbound z)
  have hheight (z : A.sch.left) : Order.height (Z z) < ⊤ :=
    (hbound z).trans_lt (ENat.natCast_lt_top d)
  have hrank {u v : A.sch.left} (h : Z u < Z v) : rank u < rank v := by
    apply ENat.natCast_lt_natCast.mp
    simpa only [rank, ENat.natCast_toNat (hheight u).ne, ENat.natCast_toNat (hheight v).ne]
      using Order.height_strictMono h (hheight u)
  obtain ⟨z, hz⟩ := Set.Finite.exists_maximalFor' rank candidates hfinite hnonempty
  obtain ⟨M, _, _, hM, y, hy, rfl, hy₀, hyq⟩ := hz.1
  obtain ⟨N, _, _, hN, w, hw, h⟩ := exists_difference P hM y hy
  have hy₀' : AV.image y ⤳ AV.image (0 : A.Point M) := by
    rw [← map_zero (A.map (Algebra.ofId k M)), AV.image_map]
    exact hy₀
  have hwy : AV.image w ⤳ AV.image y := by
    simpa only [sub_zero] using h M y 0 specializes_rfl hy₀'
  have hyw : AV.image y ⤳ AV.image w := by
    by_contra hn
    have hlt : rank (AV.image y) < rank (AV.image w) :=
      hrank (lt_of_le_not_ge hwy.closure_subset fun hle =>
        hn (specializes_iff_closure_subset.mpr hle))
    have hcandidate : AV.image w ∈ candidates :=
      ⟨N, inferInstance, inferInstance, hN, w, hw, rfl, hwy.trans hy₀, hwy.trans hyq⟩
    exact hlt.not_ge (hz.2 hcandidate hlt.le)
  let B : AV.Subvariety A :=
    { carrier := closure {AV.image y}
      closed := isClosed_closure
      connected := isIrreducible_singleton.closure.isConnected
      zero := specializes_iff_mem_closure.mp hy₀
      sub := fun a b ha hb => specializes_iff_mem_closure.mp <| hyw.trans <|
        h k a b (specializes_iff_mem_closure.mpr ha) (specializes_iff_mem_closure.mpr hb) }
  have hq : q ∈ B.carrier := specializes_iff_mem_closure.mp hyq
  exact ⟨M, inferInstance, inferInstance, hM, y, hy, B.eq_univ_of_dim (hP B x hq)⟩

end SectionConjecture.Standard.KummerImage
