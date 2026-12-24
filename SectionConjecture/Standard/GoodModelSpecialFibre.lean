import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.PartI.Defect
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import SectionConjecture.Standard.ConnectedEtale

/-!
# The special fibre of a good model and its p-rank

For the choice of a prime in draft §5 (`splitglobal.tex` l.29–40), identify the points of
the special fibre with those of an abelian variety over the residue field. A point of order
`p` over a finite extension gives a nontrivial geometric `p`-torsion point.
-/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard

noncomputable section

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}

local notation "κ" => IsLocalRing.ResidueField O

/-- The special fibre of a good model as a finite-field Frobenius polynomial input.
Its relative dimension is the dimension of the generic fibre and its points are the
points of the good model over the residue field and its extensions (`splitglobal.tex`,
lines 32–39). -/
theorem exists_specialFibre (𝒜 : A.GoodModel O) :
    ∃ G : AGp (Sp κ), G.AbVar ∧ (∀ x, G.alg.π.rdim x = A.dimNat) ∧
      (∀ {L : Type} [Field L] (i : κ →+* L),
        Nonempty (G.pt (Sp.pt i) ≃+ 𝒜.PointOf (i.comp (IsLocalRing.residue O)))) := by
  let : IsSFT 𝒜.sch.hom := { }
  let M := AGp.fromCommOver 𝒜.sch
  let t := Sp.map (IsLocalRing.residue O)
  let G := M.baseChange t
  let c := M.cart t
  have hM : M.Good := ⟨𝒜.smooth, 𝒜.geometricallyConnected⟩
  have hG : G.Good := hM.of_cart c
  have hProper : IsProper G.alg.π :=
    MorphismProperty.of_isPullback (P := @IsProper) c.alg.pb 𝒜.proper
  refine ⟨G, (AGp.abVar_iff_of_field G).mpr ⟨hProper, hG.geomIntegral⟩, ?_, ?_⟩
  · intro x
    let j := Sp.map (algebraMap O k)
    let H := M.baseChange j
    let d := M.cart j
    let : Smooth M.alg.π := hM.smooth
    have hH : H.Good := hM.of_cart d
    let : Smooth H.alg.π := hH.smooth
    let : GeometricallyConnected H.alg.π := hH.geo
    let : ConnectedSpace H.alg.X := GeometricallyConnected.connectedSpace_of_subsingleton H.alg.π
    let : ConnectedSpace 𝒜.sch.left :=
      GeometricallyConnected.connectedSpace 𝒜.sch.hom 𝒜.sch.hom.isOpenMap
    let y : H.alg.X := Classical.choice (inferInstance : Nonempty H.alg.X)
    have hDimH : (H.alg.π.rdim y : WithBot ℕ∞) = topologicalKrullDim H.alg.X :=
      H.alg.π.rdim_eq_dim y
    have hDimA : topologicalKrullDim H.alg.X = topologicalKrullDim A.sch.left :=
      IsHomeomorph.topologicalKrullDim_eq _
        ((Over.forget _).mapIso 𝒜.generic).hom.homeomorph.isHomeomorph
    have hdim : A.dimNat = H.alg.π.rdim y := by
      change (WithBot.unbotD 0 (topologicalKrullDim A.sch.left)).toNat = _
      rw [← hDimA, ← hDimH]
      simp
    rw [hdim, Scheme.Hom.rdim_baseChange c.alg.pb, Scheme.Hom.rdim_baseChange d.alg.pb]
    exact 𝒜.sch.hom.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace _ _
  · intro L _ i
    let e : 𝒜.PointOf (i.comp (IsLocalRing.residue O)) ≃+
        M.pt (Sp.pt (i.comp (IsLocalRing.residue O))) :=
      { toEquiv := Additive.toMul.trans (M.evalOver _)
        map_add' _ _ := rfl }
    exact ⟨(c.pt (by simp [t])).trans e.symm⟩

end

open TauCeti
open scoped MonObj CategoryTheory.Obj

/-- If the order of the special fibre's group of points over a finite residue extension is
divisible by `p`, then the special fibre has positive `p`-rank (draft §5,
`splitglobal.tex` l.35–40). -/
theorem pos_pRank_of_dvd_card_pointOf {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} (𝒜 : A.GoodModel O) {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] [Finite L] (i : IsLocalRing.ResidueField O →+* L)
    (hfinite : Nat.card (𝒜.PointOf (i.comp (IsLocalRing.residue O))) ≠ 0)
    (hdvd : p ∣ Nat.card (𝒜.PointOf (i.comp (IsLocalRing.residue O)))) :
    0 < 𝒜.pRank p := by
  let f := i.comp (IsLocalRing.residue O)
  let : Algebra (IsLocalRing.ResidueField O) L := i.toAlgebra
  let j : L →ₐ[IsLocalRing.ResidueField O] AlgebraicClosure (IsLocalRing.ResidueField O) :=
    IsAlgClosed.lift
  have hj : j.toRingHom.comp f = specialGeometric O :=
    RingHom.ext fun x => j.commutes (IsLocalRing.residue O x)
  let u := 𝒜.pointMap j.toRingHom hj
  have hu : Function.Injective u := by
    let s := Spec.map (CommRingCat.ofHom j.toRingHom)
    have : Flat s := by
      change Flat (Spec.map (CommRingCat.ofHom j.toRingHom))
      rw [Flat.SpecMap_iff]
      exact RingHom.Flat.of_isField (Field.toIsField L) j.toRingHom
    have : Surjective s := ⟨Function.surjective_to_subsingleton _⟩
    have : Epi s := Flat.epi_of_flat_of_surjective s
    intro x y hxy
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    apply (cancel_epi s).mp
    exact congrArg (fun z : 𝒜.PointOf (specialGeometric O) => (Additive.toMul z).left) hxy
  have : Finite (𝒜.PointOf f) := Nat.finite_of_card_ne_zero hfinite
  obtain ⟨a, ha⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have ha₀ : a ≠ 0 := by
    intro h
    exact (Fact.out : p.Prime).ne_one (by simpa [h] using ha.symm)
  have han : p • a = 0 := ha ▸ addOrderOf_nsmul_eq_zero a
  let t := Spec.map (CommRingCat.ofHom (specialGeometric O))
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric 𝒜.sch t p
  have hcard (n : ℕ) :
      Nat.card (TateModuleLevel p (𝒜.PointOf (specialGeometric O)) n) = (p ^ n) ^ r :=
    (Nat.card_congr
      (Equiv.subtypeEquivRight fun _ => AddSubgroup.torsionBy.nsmul_iff)).trans (hr n)
  have hRank : 𝒜.pRank p = r := TateModule.finrank_eq_of_natCard hcard
  rw [hRank]
  apply Nat.pos_of_ne_zero
  intro hr₀
  have hcard₁ : Nat.card (TateModuleLevel p (𝒜.PointOf (specialGeometric O)) 1) = 1 := by
    simpa [hr₀] using hcard 1
  have hsub := (Nat.card_eq_one_iff_unique.mp hcard₁).1
  let b : TateModuleLevel p (𝒜.PointOf (specialGeometric O)) 1 :=
    ⟨u a, AddSubgroup.torsionBy.nsmul_iff.mpr (by rw [pow_one, ← map_nsmul, han, map_zero])⟩
  have hb : u a = 0 := congrArg Subtype.val (hsub.elim b 0)
  exact ha₀ (hu (hb.trans u.map_zero.symm))

end SectionConjecture.Standard
