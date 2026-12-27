import SectionConjecture.AbelianVarieties.AtlasLine
import SectionConjecture.LogBound.Extension.Geometric
import SectionConjecture.LogBound.PeriodBoxes.ConjugateBounds
import SectionConjecture.LogBound.TorusCharts.MarkedVertices

/-!
# A ground cut for a chart on the geometric target

Trmark 437–462 and Proof-GroundFields §4. The projection from the
geometric target is integral even when the extension of constants
is infinite. Cut out the image of the excluded set before choosing
the coordinates of the period box.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open SAV AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates
open PeriodBoxes

/-- A chart denominator nonzero at the origin stays nonzero on the image of its principal
open, over every extension field. This is the choice of principal chart in trmark 437–462. -/
theorem exists_chart_unit_open {k : Type} [Field k] {G : AbVar k}
    (O : OriginChart G) (d : O.R) (hd : O.origin d ≠ 0) :
    ∃ U : G.sch.left.Opens, (schemePt (0 : G.Point k)).support ∈ U ∧
      U ≤ O.emb.opensRange ∧ ∀ {K : Type} [Field K] [Algebra k K] (x : G.Point K),
        (schemePt x).support ∈ U → ∃ f : O.R →ₐ[k] K, O.point f = x ∧ f d ≠ 0 := by
  let V := PrimeSpectrum.basicOpen d
  let U : G.sch.left.Opens :=
    ⟨O.emb '' (V : Set (PrimeSpectrum O.R)), O.emb.isOpenEmbedding.isOpenMap _ V.isOpen⟩
  have hU : U ≤ O.emb.opensRange := by
    rintro y ⟨q, _, rfl⟩
    exact ⟨q, rfl⟩
  have hs {K : Type} [Field K] [Algebra k K] (f : O.R →ₐ[k] K) :
      (schemePt (O.point f)).support = O.emb (Chart.support f) := by
    change (Additive.toMul (O.point f)).left (IsLocalRing.closedPoint K) = _
    rw [show (IsLocalRing.closedPoint K : PrimeSpectrum K) = default from Subsingleton.elim _ _]
    exact Chart.point_image f
  refine ⟨U, ?_, hU, ?_⟩
  · rw [← O.point_origin, hs]
    exact ⟨Chart.support O.origin, (PrimeSpectrum.mem_basicOpen d _).mpr hd, rfl⟩
  · intro K _ _ x hx
    obtain ⟨f, rfl⟩ := (O.toChart.exists_point_iff x).mpr (hU hx)
    obtain ⟨q, hq, he⟩ := hx
    have e : q = Chart.support f := O.emb.isOpenEmbedding.injective (he.trans (hs f))
    have hf : Chart.support f ∈ V := e ▸ hq
    exact ⟨f, rfl, (PrimeSpectrum.mem_basicOpen d (Chart.support f)).mp hf⟩

section

open scoped MonObj

attribute [local instance] pullbackGrpObj

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G₀ : AbVar k} (P : Projector G₀ p)

/-- The origin on the geometric target lies over the origin of the arithmetic model.
This identifies the base point of the working chart in trmark 437–462. -/
theorem target_zero_support :
    (pullback.fst P.A.sch.hom (ground P)) (schemePt (0 : (target P).Point k)).support =
      (0 : (model P.A).ratPt).val.support := by
  have hone : ((Over.mapPullbackAdj (ground P)).homEquiv (spec k k) P.A.sch).symm
      (1 : spec k k ⟶ (target P).sch) =
        (1 : (Over.map (ground P)).obj (spec k k) ⟶ P.A.sch) :=
    ((yonedaGrpObjIsoOfRepresentableBy _ _ (pullbackRepresentableBy (ground P) P.A.sch)).hom.app
      (Opposite.op (spec k k))).hom.map_one
  have hleft := pullback_homEquiv_symm_left (ground P) P.A.sch
    (1 : spec k k ⟶ (target P).sch)
  rw [hone] at hleft
  have hproj : (1 : spec k k ⟶ (target P).sch).left ≫
      pullback.fst P.A.sch.hom (ground P) =
        ground P ≫ (1 : spec P.F P.F ⟶ P.A.sch).left := by
    rw [← hleft]
    simp [Hom.one_def, SAV.spec, Over.map_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id]
  change ((1 : spec k k ⟶ (target P).sch).left ≫ pullback.fst P.A.sch.hom (ground P))
      (IsLocalRing.closedPoint k) =
    (1 : spec P.F P.F ⟶ P.A.sch).left (IsLocalRing.closedPoint P.F)
  rw [hproj]
  let origin : Spec (.of P.F) ⟶ P.A.sch.left := (1 : spec P.F P.F ⟶ P.A.sch).left
  change origin (ground P (IsLocalRing.closedPoint k)) = origin (IsLocalRing.closedPoint P.F)
  exact congrArg (fun x : PrimeSpectrum P.F => origin x) (Subsingleton.elim _ _)

end

variable {F k : Type} [Field F] [Field k] {A : AbVar F} {G : AbVar k} {incl : F →+* k}

/-- A rational point has just one point in its topological fibre
after extending the ground field, also for infinite extensions. -/
theorem eq_over_rational (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
    (y : (model A).ratPt) {x z : G.sch.left}
    (hx : a.hom x = y.val.support) (hz : a.hom z = y.val.support) : x = z := by
  let i := SFT.Cart.base (Sp.map incl)
  let s := (model A).alg.sectionEquiv y
  let t := i.liftMap a s
  have hr : Set.range t.hom = a.hom ⁻¹' Set.range s.hom :=
    SnPair.range_pullback (i.comm_liftMap a s).pb
  have h (u : G.sch.left) (hu : a.hom u = y.val.support) : u ∈ Set.range t.hom := by
    rw [hr]
    exact ⟨IsLocalRing.closedPoint F, hu.symm⟩
  obtain ⟨p, hp⟩ := h x hx
  obtain ⟨q, hq⟩ := h z hz
  exact hp.symm.trans ((congrArg t.hom (Subsingleton.elim p q)).trans hq)

/-- A cut on the ground variety whose entire inverse image lies
on the chosen open. This works for any integral extension of constants. -/
theorem exists_ground_cut (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
    (hi : incl.IsIntegral) (U : G.sch.left.Opens)
    (x : G.sch.left) (hx : a.hom x = (0 : (model A).ratPt).val.support) (hu : x ∈ U) :
    ∃ V : Cut A, a.hom ⁻¹ᵁ V.locus ≤ U := by
  have : IsIntegralHom a.hom := MorphismProperty.of_isPullback a.pb.flip
    (show IsIntegralHom (Sp.map incl) from IsIntegralHom.SpecMap_iff.mpr hi)
  let W : (model A).alg.X.Opens := ⟨(a.hom '' (U : Set G.sch.left)ᶜ)ᶜ,
    (a.hom.isClosedMap _ U.isOpen.isClosed_compl).isOpen_compl⟩
  have hw : (0 : (model A).ratPt).val.support ∈ W := by
    rintro ⟨z, hz, he⟩
    exact hz ((eq_over_rational a 0 hx he) ▸ hu)
  obtain ⟨V, hV⟩ := Cut.exists_le hw
  refine ⟨V, fun z hz => ?_⟩
  by_contra h
  exact hV hz ⟨z, h, rfl⟩

variable {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)] {G₀ : AbVar k}
  (P : Projector G₀ p)

/-- The inclusion defining the geometric target is integral. -/
theorem incl_isIntegral [CharZero k] [Algebra.IsAlgebraic ℚ k] : P.incl.IsIntegral := by
  let : Algebra P.F k := P.incl.toAlgebra
  have : IsScalarTower ℚ P.F k := .of_algebraMap_eq' (RingHom.ext_rat _ _)
  have := Algebra.IsAlgebraic.tower_top (K := ℚ) (A := k) P.F
  exact algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral P.F k)

/-- The pullback of a ground cut inside the principal chart.
The chart representative is available over every extension field. -/
theorem exists_chart_cut (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
    (hi : incl.IsIntegral)
    (h₀ : a.hom (schemePt (0 : G.Point k)).support = (0 : (model A).ratPt).val.support)
    (O : OriginChart G) (d : O.R) (hd : O.origin d ≠ 0) :
    ∃ V : Cut A, ∀ {K : Type} [Field K] [Algebra k K] (x : G.Point K),
      a.hom (schemePt x).support ∈ V.locus →
        (schemePt x).support ∈ O.emb.opensRange ∧
        ∃ f : O.R →ₐ[k] K, O.point f = x ∧ f d ≠ 0 := by
  obtain ⟨U, hU, hO, h⟩ := exists_chart_unit_open O d hd
  obtain ⟨V, hV⟩ := exists_ground_cut a hi U _ h₀ hU
  exact ⟨V, fun x hx => ⟨hO (hV hx), h x (hV hx)⟩⟩

/-- Under the cartesian equivalence the absolute point lies over
the ground exponential, so every cut of the common domain applies. -/
theorem transported_mem [Algebra F ℂ] [Algebra k ℂ]
    (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
    (e : (Sp.map incl).pt (base k ℂ) = base F ℂ)
    {g : ℕ} (q : Origin A g) {ι : Type*} [Fintype ι] (V : ι → Cut A)
    (hg : 0 < g) (c : Coordinates A (2 * g)) {L : ℝ} {z : Space g}
    (hz : z ∈ ((Cut.divisors q V hg).sections c).region.domain L) (i : ι) :
    let y := (model A).exp (base F ℂ) (q.lie z)
    let x := (points G ℂ).symm (((AGp.cartAlong (model A) a).pt e).symm y)
    a.hom (schemePt x).support ∈ (V i).locus := by
  let t := AGp.cartAlong (model A) a
  let y := (model A).exp (base F ℂ) (q.lie z)
  change t.alg.hom ((t.pt e).symm y).val.support ∈ (V i).locus
  rw [← Scheme.pt.support_pt, ← t.pt_val e, AddEquiv.apply_symm_apply]
  exact Cut.inside q V hg c hz i

/-- Choose one cut before the complex embeddings, the rest of the
list, the period coordinates or the trace depth. Any smaller cut in
the list also works. The chart and unit conclusions hold on the
entire domain of the common trace, at the transported absolute point. -/
theorem exists_target_domain [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (O : OriginChart (target P)) (d : O.R) (hd : O.origin d ≠ 0) :
    let a : SFT.Cart (Sp.map P.incl) (model (target P)).alg (model P.A).alg :=
      ⟨pullback.fst P.A.sch.hom (ground P), IsPullback.of_hasPullback _ _⟩
    ∃ U : Cut P.A, ∀ [Algebra P.F ℂ] [Algebra k ℂ],
      ∀ (e : (Sp.map P.incl).pt (base k ℂ) = base P.F ℂ) {g : ℕ} (q : Origin P.A g)
        {ι : Type} [Fintype ι] (V : ι → Cut P.A) (i : ι), (V i).locus ≤ U.locus →
      ∀ (hg : 0 < g) (c : Coordinates P.A (2 * g)) (L : ℝ),
      ∀ z ∈ ((Cut.divisors q V hg).sections c).region.domain L,
        let y := (model P.A).exp (base P.F ℂ) (q.lie z)
        let x := (points (target P) ℂ).symm (((AGp.cartAlong (model P.A) a).pt e).symm y)
        (schemePt x).support ∈ O.emb.opensRange ∧
        ∃ f : O.R →ₐ[k] ℂ, O.point f = x ∧ f d ≠ 0 := by
  intro a
  obtain ⟨U, hU⟩ := exists_chart_cut a (incl_isIntegral P) (target_zero_support P) O d hd
  refine ⟨U, ?_⟩
  intro _ _ e g q ι _ V i hi hg c L z hz
  exact hU _ (hi (transported_mem a e q V hg c hz i))

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] [Algebra P.F ℂ] [Algebra k ℂ]
  {n N : ℕ} {V : Vertical.Universal (target P) n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart (target P)} {s : V.family.Normalized O} {τ : Type} {z : τ → O.R}

/-- The three domain conditions for evaluating a translated cover.
Only the values of the evaluation map on the chart are used. -/
theorem exists_onCover_domain (C : D.OnCover s z (algebraMap k ℂ))
    (u : (target P).Point ℂ → O.R →+* ℂ)
    (hu : ∀ f : O.R →ₐ[k] ℂ, u (O.point f) = f.toRingHom)
    (e : (Sp.map P.incl).pt (base k ℂ) = base P.F ℂ) :
    let a : SFT.Cart (Sp.map P.incl) (model (target P)).alg (model P.A).alg :=
      ⟨pullback.fst P.A.sch.hom (ground P), IsPullback.of_hasPullback _ _⟩
    ∃ V₀ : Cut P.A, ∀ {g : ℕ} (q : Origin P.A g) {ι : Type} [Fintype ι]
      (T : ι → Cut P.A) (i : ι), (T i).locus ≤ V₀.locus →
      ∀ (hg : 0 < g) (c : Coordinates P.A (2 * g)) (l : ℝ),
        let S := ((Cut.divisors q T hg).sections c).region.domain l
        let x := fun v => (points (target P) ℂ).symm (((AGp.cartAlong (model P.A) a).pt e).symm
          ((model P.A).exp (base P.F ℂ) (q.lie v)))
        IsOpen S ∧ (∀ v ∈ S, (schemePt (x v)).support ∈ O.emb.opensRange) ∧
          ∀ v ∈ S, u (x v) C.P.d ≠ 0 := by
  intro a
  obtain ⟨V₀, hV⟩ := exists_target_domain P O C.P.d C.P.regular
  refine ⟨V₀, ?_⟩
  intro g q ι _ T i hi hg c l S x
  have h := hV e q T i hi hg c l
  refine ⟨Region.open_domain .., fun v hv => (h v hv).1, ?_⟩
  intro v hv
  obtain ⟨f, hf, hd⟩ := (h v hv).2
  change O.point f = x v at hf
  rw [← hf, hu]
  exact hd

end
end SectionConjecture.LogBound.TraceCharts
