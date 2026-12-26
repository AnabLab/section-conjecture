import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.AbelianVarieties.SpecialMultiplication
import SectionConjecture.AbelianVarieties.SpecialPRank
import SectionConjecture.AbelianVarieties.SpecialResidue
import SectionConjecture.AbelianVarieties.Tate
import SectionConjecture.AbelianVarieties.TateLifting
import SectionConjecture.AbelianVarieties.TorsionReduction
import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.PartI.Defect
import SectionConjecture.Standard.RelativePicard

/-!
# The connected–étale sequence of an abelian scheme (#557, item A7)

Standard facts about the objects of `AbelianVarieties/GoodReduction.lean`, for an abelian
variety `A` over `k` with a good model `𝒜` over a valuation subring `O`, and an algebraically
closed extension `Ω` with a valuation subring `W` over `O`. Draft §4, `splitlocal.tex`
l.15–21: the connected–étale sequence of `𝒜[p^∞]` gives `0 → L → T → U → 0` with
`rank U = f` and `rank L = 2g − f`.

* `tateReduction_surjective`: `T → U` is onto.
* `card_tateModuleLevel_special`: `𝒜(κ(W))[p^n] ≅ (ℤ/p^n)^f` in cardinality, where `f` is the
  `p`-rank. In every characteristic, multiplication by `p` on the geometric special fibre is
  finite and surjective, so each point at level `n` has `p ^ f` lifts to level `n + 1`.
  Then `U` is free of rank `f` (`finrank_specialTate`, proved here), and
  `rank L + f = rank T` (`finrank_connectedTate_add_pRank`, proved here).
* `pRank_le_dimNat`: `f ≤ g` when `p` is the residue characteristic (proved here, from
  `AV.card_torsion_geometric_le`: the geometric special fibre has at most `p ^ g` points of
  order `p`).
* `SmoothProjCurve.HasGoodReduction.jacobian`: the Jacobian of a curve with good reduction has
  good reduction, because it is an Albanese variety of the curve over every extension with a
  point (`SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese`). That result rests
  on the relative Jacobian over the valuation ring of the inertia field
  (`SmoothProjCurve.GoodModel.exists_relativeJacobian_of_henselian`) and descent of good
  reduction (`Standard.GoodReductionDescent.hasGoodReduction_of_inertiaField`).

Searched Mathlib, TauCeti and openai/math. openai/math has `p`-divisible groups over fields
(`OAI/AlgebraicGeometry/GroupSchemes/`) and the Néron extension property of homomorphisms of
abelian schemes over a DVR (`AbelianScheme/HomExtension.lean`). It has no reduction of torsion
points over a valuation ring, and no Picard scheme of a relative curve. Its ordinary-locus
development (`ArithmeticGeometry/OrdinaryLocus/Openness/`) bounds the `p`-torsion of a fibre in
characteristic `p`, which gives `pRank_le_dimNat`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti

namespace SectionConjecture.Standard

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
  {Ω : Type} [Field Ω] [Algebra k Ω] {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O) (p : ℕ) [Fact p.Prime]

/-- **Standard result.** Over a valuation ring `W` with algebraically closed fraction field `Ω`,
reduction of `p`-power torsion points of an abelian scheme is onto the `p`-power torsion of the
special fibre, and so `T_p A(Ω) → T_p 𝒜(κ(W))` is onto. The kernel of `[p^n]` is finite flat
over `W`. Going down gives a point of the generic fibre specializing to any given `κ(W)`-point.
Its closure is a copy of `Spec W` since `Ω` is algebraically closed and `W` is integrally closed.
Thus each level has a finite nonempty set of lifts, and König's lemma gives compatible lifts.
This is the étale quotient in the connected–étale sequence of `𝒜[p^∞]`:
J. Tate, *p-divisible groups*, in Proc. Conf. Local Fields (Driebergen, 1966), Springer 1967,
§2. -/
theorem tateReduction_surjective [IsAlgClosed Ω] :
    Function.Surjective (𝒜.tateReduction hW p) := by
  have (n : ℕ) : Finite (TateModuleLevel p (A.Point Ω) n) :=
    (AV.finite_and_surjective_torsionReduction 𝒜 hW p n).1
  exact AV.tateMap_surjective_of_levelMap_surjective p (𝒜.reduction hW) fun n =>
    (AV.finite_and_surjective_torsionReduction 𝒜 hW p n).2

open scoped MonObj CategoryTheory.Obj in
/-- **Standard result.** The `p^n`-torsion of the special fibre over an algebraically closed
field has `p^{nf}` points, where `f = 𝒜.pRank p`. For `p` the residue characteristic,
`A₀[p^n](κ̄) ≅ (ℤ/p^n)^f` (D. Mumford, *Abelian Varieties*, 2nd ed., 1974, §15, and §4, Application 2
for `p` prime to the characteristic, where `f = 2g`). The points of the finite
group scheme `A₀[p^n]` over an algebraically closed field don't depend on that field, so
`κ(W)` gives the same count as the algebraic closure of the residue field of `O` that
defines `pRank`. -/
theorem card_tateModuleLevel_special [IsAlgClosed Ω] (n : ℕ) :
    Nat.card (TateModuleLevel p (𝒜.PointOf (residueMap hW)) n) = (p ^ n) ^ 𝒜.pRank p := by
  have card_level {R : Type} [CommRing R] (f : O →+* R) (j : ℕ) :
      Nat.card (TateModuleLevel p (𝒜.PointOf f) j) =
        Nat.card {x : specOver f ⟶ 𝒜.sch // x ^ (p ^ j) = 1} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)
  let t := Spec.map (CommRingCat.ofHom (specialGeometric O))
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric 𝒜.sch t p
  have hRank : 𝒜.pRank p = r :=
    TateModule.finrank_eq_of_natCard fun j => (card_level (specialGeometric O) j).trans (hr j)
  obtain ⟨i, hi⟩ := exists_residueMap_factor hW
  have h := AV.card_torsion_geometric_extension 𝒜.sch t (Spec.map (CommRingCat.ofHom i))
    (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hi] at h
  rw [card_level, hRank]
  exact h.trans (hr n)

/-- `U` is a free `ℤ_p`-module. -/
theorem free_specialTate [IsAlgClosed Ω] : Module.Free ℤ_[p] (𝒜.SpecialTate hW p) :=
  TateModule.free_of_natCard (card_tateModuleLevel_special 𝒜 hW p)

/-- `U` is a finitely generated `ℤ_p`-module. -/
theorem finite_specialTate [IsAlgClosed Ω] : Module.Finite ℤ_[p] (𝒜.SpecialTate hW p) :=
  TateModule.finite_of_natCard (card_tateModuleLevel_special 𝒜 hW p)

/-- **`rank U = f`** (draft §4 l.20). -/
theorem finrank_specialTate [IsAlgClosed Ω] :
    Module.finrank ℤ_[p] (𝒜.SpecialTate hW p) = 𝒜.pRank p :=
  TateModule.finrank_eq_of_natCard (card_tateModuleLevel_special 𝒜 hW p)

/-- **`rank L + f = rank T`** (draft §4 l.20). With `rank T = 2g` (`card_tateModuleLevel_eq`,
item A6), this is `rank L = 2g − f`. -/
theorem finrank_connectedTate_add_pRank [CharZero k] [IsAlgClosed Ω] :
    Module.finrank ℤ_[p] (𝒜.connectedTate hW p) + 𝒜.pRank p =
      Module.finrank ℤ_[p] (TateModule p (A.Point Ω)) := by
  obtain ⟨r, hr⟩ := AV.tate_card A Ω p
  have : Module.Finite ℤ_[p] (TateModule p (A.Point Ω)) := TateModule.finite_of_natCard hr
  have := finite_specialTate 𝒜 hW p
  have h := LinearMap.rank_range_add_rank_ker (𝒜.tateReduction hW p)
  rw [LinearMap.range_eq_top.mpr (tateReduction_surjective 𝒜 hW p), rank_top] at h
  have hU : Module.rank ℤ_[p] (𝒜.SpecialTate hW p) < Cardinal.aleph0 := Module.rank_lt_aleph0 _ _
  have hL : Module.rank ℤ_[p] (𝒜.connectedTate hW p) < Cardinal.aleph0 :=
    (Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 _ _)
  rw [← finrank_specialTate 𝒜 hW p, add_comm]
  unfold Module.finrank
  rw [← h]
  exact (Cardinal.toNat_add hU hL).symm

/-- **Standard result.** The `p`-rank is at most the dimension when `p` is the residue
characteristic: `A₀[p](κ̄) ≅ (ℤ/p)^f` with `0 ≤ f ≤ g` (D. Mumford, *Abelian Varieties*, 2nd ed.,
1974, §15). The special fibre has the dimension of the generic fibre, since `𝒜` is
smooth and proper. -/
theorem pRank_le_dimNat [CharP (IsLocalRing.ResidueField O) p] : 𝒜.pRank p ≤ A.dimNat := by
  let t := Spec.map (CommRingCat.ofHom (specialGeometric O))
  let j := Spec.map (CommRingCat.ofHom (algebraMap O k))
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric 𝒜.sch t p
  have hRank : 𝒜.pRank p = r := TateModule.finrank_eq_of_natCard fun n =>
    (Nat.card_congr (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)).trans
      (hr n)
  -- The geometric special fibre has the dimension of the special fibre: `κ̄` is algebraic over
  -- the image of `O`.
  have ht : topologicalKrullDim (pullback 𝒜.sch.hom t : Scheme) =
      topologicalKrullDim (𝒜.sch.hom.fiber (t (IsLocalRing.closedPoint _))) := by
    refine AV.topologicalKrullDim_pullback_eq_fiber 𝒜.sch t ?_
    obtain ⟨ψ, hψ⟩ := AV.exists_descResidueField_comp (CommRingCat.ofHom (specialGeometric O))
    rw [CommRingCat.hom_ofHom] at hψ
    let := ((Spec (.of O)).descResidueField (Scheme.stalkClosedPointTo t)).hom.toAlgebra
    have hint : (specialGeometric O).IsIntegral :=
      RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _
        IsLocalRing.residue_surjective) (Algebra.IsIntegral.isIntegral (R := _))
    rw [← hψ] at hint
    have : Algebra.IsIntegral _ _ := ⟨RingHom.IsIntegral.tower_top _ _ hint⟩
    infer_instance
  -- The generic fibre `A` has the dimension of the fibre at the generic point: `k` is the
  -- fraction field of `O`.
  have hj : topologicalKrullDim (pullback 𝒜.sch.hom j : Scheme) =
      topologicalKrullDim (𝒜.sch.hom.fiber (j (IsLocalRing.closedPoint _))) := by
    refine AV.topologicalKrullDim_pullback_eq_fiber 𝒜.sch j ?_
    obtain ⟨ψ, hψ⟩ := AV.exists_descResidueField_comp (CommRingCat.ofHom (algebraMap O k))
    rw [CommRingCat.hom_ofHom] at hψ
    let := ((Spec (.of O)).descResidueField (Scheme.stalkClosedPointTo j)).hom.toAlgebra
    suffices hs : Function.Surjective
        (algebraMap ((Spec (.of O)).residueField (j (IsLocalRing.closedPoint _))) k) by
      have := Algebra.isIntegral_of_surjective hs
      infer_instance
    intro z
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := O) z
    refine ⟨ψ a / ψ b, ?_⟩
    rw [map_div₀]
    exact congrArg₂ (· / ·) (RingHom.congr_fun hψ a) (RingHom.congr_fun hψ b)
  obtain ⟨g, hg⟩ := AV.exists_topologicalKrullDim_fiber 𝒜.sch (t (IsLocalRing.closedPoint _))
  have hdim : A.dimNat = g := by
    change (WithBot.unbotD 0 (topologicalKrullDim A.sch.left)).toNat = g
    rw [show topologicalKrullDim A.sch.left = topologicalKrullDim (pullback 𝒜.sch.hom j : Scheme)
      from (IsHomeomorph.topologicalKrullDim_eq _
        ((Over.forget _).mapIso 𝒜.generic).hom.homeomorph.isHomeomorph).symm, hj,
      AV.topologicalKrullDim_fiber_eq 𝒜.sch _ (t (IsLocalRing.closedPoint _)), hg]
    simp
  have h := AV.card_torsion_geometric_le 𝒜.sch t p g (ht.trans hg)
  rw [show p = p ^ 1 from (pow_one p).symm, hr 1, pow_one] at h
  rw [hRank, hdim]
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp h

/-- **Standard result.** A curve with good reduction over a discrete valuation ring has a
Jacobian with good reduction: for a smooth proper model `𝒳` with geometrically connected
fibres, `Pic⁰_{𝒳/O}` is an abelian scheme whose generic fibre is the Jacobian.
S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Springer 1990, §9.4, Proposition 4 (and
§9.3 for the representability of the relative Picard functor).
Proof: the Jacobian is an Albanese variety of the curve over every extension with a point
(`SmoothProjCurve.isAlbanese_abelJacobi`), so
`SmoothProjCurve.GoodModel.hasGoodReduction_of_forall_isAlbanese` applies; like that result, this
assumes that the residue field of `O` is perfect. -/
theorem _root_.SectionConjecture.SmoothProjCurve.HasGoodReduction.jacobian
    {X : SmoothProjCurve k} [IsDiscreteValuationRing O] [PerfectField (IsLocalRing.ResidueField O)]
    (h : X.HasGoodReduction O) :
    X.jacobian.HasGoodReduction O := by
  obtain ⟨𝒳⟩ := h
  exact 𝒳.hasGoodReduction_of_forall_isAlbanese (J := X.jacobian.toTC)
    fun L _ _ x ↦ ⟨_, X.isAlbanese_abelJacobi L x⟩

end SectionConjecture.Standard
