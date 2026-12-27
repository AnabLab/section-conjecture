import SectionConjecture.LogBound.TraceCharts.TargetDomain
import SectionConjecture.LogBound.TraceCharts.TargetEvaluation
import SectionConjecture.LogBound.TraceCharts.RouteSample

/-!
# Growth of the moving discs on the common period domain

The projection need only be integral on the inverse image of the
cut. Bound each section using the finite subalgebra it generates.

None of this depends on a complex embedding of `k`: the discs live
over every complex point above the cut, and the period evaluation
over a translated cover exists at every extension of the ground
embedding (`periodEvaluation`), not only at the embedding along which
the cover was translated.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open SAV AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Projection Projection.Geometry Vertical Trace TraceRows AV Counterexample.Coordinates
open PeriodBoxes

section Integral

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (q : Origin A g) {ι : Type} [Fintype ι] (V : ι → Cut A) (hg : 0 < g) (i : ι)

/-- The estimate on an affine cut holds also for integral algebras. -/
theorem integral_le {R : Type} [CommRing R]
    {f : Γ((model A).alg.X, (V i).locus) →+* R} (hf : f.IsIntegral) (d : R) :
    ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
      ∀ z ∈ ((Cut.divisors q V hg).sections c).region.domain L,
      ∀ φ : R →+* ℂ, (∀ t, φ (f t) = ((model A).exp (base F ℂ) (q.lie z)).val.eval
        ((model A).alg.X.rawOf (V i).locus t)) → ‖φ d‖ ≤ Real.exp (C * (1 + L)) := by
  let R₀ := Γ((model A).alg.X, (V i).locus)
  let := f.toAlgebra
  let E := Algebra.adjoin R₀ ({d} : Set R)
  have hi : IsIntegral R₀ d := hf d
  have hfin : Module.Finite R₀ E := Algebra.finite_adjoin_simple_of_isIntegral hi
  let d' : E := ⟨d, Algebra.subset_adjoin (Set.mem_singleton d)⟩
  obtain ⟨C, hC, h⟩ := Cut.algebra_le q V hg i (RingHom.finite_algebraMap.mpr hfin) d'
  exact ⟨C, hC, fun c L hL z hz φ hφ =>
    h c L hL z hz (φ.comp E.val.toRingHom) hφ⟩

/-- All complex lifts on this cut, in every system of period coordinates. -/
def overPeriod {R : Type} [CommRing R] (π : Sp R ⟶ (model A).alg.X)
    (L : ℝ) (φ : R →+* ℂ) : Prop :=
  ∃ (c : Coordinates A (2 * g)) (z : Space g),
    z ∈ ((Cut.divisors q V hg).sections c).region.domain L ∧
      π.pt (Sp.pt φ) = ((model A).exp (base F ℂ) (q.lie z)).val

theorem growth_overPeriod {R : Type} [CommRing R] (π : Sp R ⟶ (model A).alg.X)
    (hπ : (π.app (V i).locus).hom.IsIntegral) :
    Growth (overPeriod q V hg π) := by
  intro d
  have hw : (Sp R).RegOn (π ⁻¹ᵁ (V i).locus) (Sp.raw d) := fun x _ => Sp.regAt_raw d x
  obtain ⟨C, hC, h⟩ := integral_le q V hg i hπ hw.sectionOf
  refine ⟨C, hC, fun L hL φ hφ => ?_⟩
  obtain ⟨c, z, hz, hy⟩ := hφ
  let y := Sp.pt φ
  have hx : (π.pt y).support ∈ (V i).locus := hy.symm ▸ Cut.inside q V hg c hz i
  have hv : y.support ∈ π ⁻¹ᵁ (V i).locus := hx
  let ψ := y.evalOs.comp ((Sp R).germOs (π ⁻¹ᵁ (V i).locus) y.support hv)
  have he : ψ hw.sectionOf = φ d := by
    rw [RingHom.comp_apply, hw.germOs_sectionOf, ← Scheme.pt.eval_def, Sp.eval_raw]
    exact DFunLike.congr_fun (Sp.toRingHom_pt φ) d
  rw [← he]
  refine h c L hL z hz ψ (fun t => ?_)
  change π.pt y = _ at hy
  rw [← hy, Scheme.pt.eval_def, Scheme.rawOf_apply _ _ hx, Scheme.pt.evalOs_pt]
  exact congrArg y.evalOs (π.mapOs_germOs _ y.support hx t).symm

end Integral

section Principal

variable {F k : Type} [Field F] [Field k] {A : AbVar F} {G : AbVar k} {incl : F →+* k}

/-- A finite cover of an open inside an integral extension is integral
on any affine open whose whole inverse image lies in that open. -/
theorem integral_on_open {X Y : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S]
    (π : X ⟶ Y) [IsIntegralHom π] (e : Sp R ⟶ X) [IsOpenImmersion e]
    (f : R →+* S) (hf : f.Finite) (U : Y.Opens) (hU : IsAffineOpen U)
    (he : π ⁻¹ᵁ U ≤ e.opensRange) :
    ((Sp.map f ≫ e ≫ π).app U).hom.IsIntegral := by
  have hπ := π.isIntegral_app U hU
  have := e.isIso_app _ he
  have he' := RingHom.Finite.of_surjective (e.app (π ⁻¹ᵁ U)).hom
    (ConcreteCategory.bijective_of_isIso (e.app _)).2
  have : IsIntegralHom (Sp.map f) := IsIntegralHom.SpecMap_iff.mpr hf.to_isIntegral
  have hf' := (Sp.map f).isIntegral_app _ ((hU.preimage π).preimage_of_isOpenImmersion e he)
  exact RingHom.IsIntegral.trans _ _ (RingHom.IsIntegral.trans _ _ hπ he'.to_isIntegral) hf'

variable (O : OriginChart G) (d : O.R)

/-- The principal open used to construct the translated chart. -/
def principalEmb : Sp (Localization.Away d) ⟶ G.sch.left :=
  Sp.map (algebraMap O.R (Localization.Away d)) ≫ O.emb

instance : IsOpenImmersion (principalEmb O d) := by
  have : IsOpenImmersion (Sp.map (algebraMap O.R (Localization.Away d))) :=
    inferInstanceAs (IsOpenImmersion (Spec.map
      (CommRingCat.ofHom (algebraMap O.R (Localization.Away d)))))
  unfold principalEmb
  infer_instance

theorem mem_principalEmb_iff {x : G.sch.left} :
    x ∈ (principalEmb O d).opensRange ↔
      ∃ q : PrimeSpectrum O.R, q ∈ PrimeSpectrum.basicOpen d ∧ O.emb q = x := by
  let j := Sp.map (algebraMap O.R (Localization.Away d))
  have : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (Spec.map
    (CommRingCat.ofHom (algebraMap O.R (Localization.Away d)))))
  have hj : j.opensRange = PrimeSpectrum.basicOpen d :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of O.R) d
  rw [← hj]
  exact ⟨fun ⟨q, h⟩ => ⟨j q, ⟨q, rfl⟩, h⟩, fun ⟨_, ⟨q, rfl⟩, h⟩ => ⟨q, h⟩⟩

private theorem support_chart {K : Type} [Field K] [Algebra k K] (f : O.R →ₐ[k] K) :
    (schemePt (O.point f)).support = O.emb (Chart.support f) := by
  change (Additive.toMul (O.point f)).left (IsLocalRing.closedPoint K) = _
  rw [show (IsLocalRing.closedPoint K : PrimeSpectrum K) = default from Subsingleton.elim _ _]
  exact Chart.point_image f

theorem principal_value [Algebra k ℂ] (x : G.Point ℂ)
    (hx : (schemePt x).support ∈ (principalEmb O d).opensRange) :
    (schemePt x).support ∈ O.emb.opensRange ∧ chartValue O x d ≠ 0 := by
  obtain ⟨q, hq, he⟩ := (mem_principalEmb_iff O d).mp hx
  have h : (schemePt x).support ∈ O.emb.opensRange := ⟨q, he⟩
  refine ⟨h, ?_⟩
  obtain ⟨f, rfl⟩ := (O.toChart.exists_point_iff x).mpr h
  have e : q = Chart.support f := O.emb.isOpenEmbedding.injective (he.trans (support_chart O f))
  rw [chartValue_point]
  exact (PrimeSpectrum.mem_basicOpen d (Chart.support f)).mp (e ▸ hq)

/-- One cut with the full inverse image inside the translated chart. -/
theorem exists_principalCut (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
    (hi : incl.IsIntegral)
    (h₀ : a.hom (schemePt (0 : G.Point k)).support = (0 : (model A).ratPt).val.support)
    (hd : O.origin d ≠ 0) :
    ∃ V : Cut A, a.hom ⁻¹ᵁ V.locus ≤ (principalEmb O d).opensRange := by
  apply exists_ground_cut a hi _ _ h₀
  rw [mem_principalEmb_iff, ← O.point_origin, support_chart]
  exact ⟨Chart.support O.origin, (PrimeSpectrum.mem_basicOpen d _).mpr hd, rfl⟩

end Principal

/-- Choose the cut for the geometric target before the other cuts,
the period coordinates and the scale. Use `C.P.regular` for the
denominator of a translated cover. -/
theorem exists_target_principal {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)] {G₀ : AbVar k}
    (P : Projector G₀ p) (O : OriginChart (target P)) (d : O.R) (hd : O.origin d ≠ 0) :
    ∃ U : Cut P.A, ∀ T : Cut P.A, T.locus ≤ U.locus →
      (targetCart P).hom ⁻¹ᵁ T.locus ≤ (principalEmb O d).opensRange := by
  obtain ⟨U, hU⟩ := exists_principalCut O d (targetCart P)
    (incl_isIntegral P) (target_zero_support P) hd
  exact ⟨U, fun _ h => ((targetCart P).hom.preimage_mono h).trans hU⟩

section Projection

variable {F k : Type} [Field F] [Field k] {A : AbVar F} {G : AbVar k} {incl : F →+* k}
  (a : SFT.Cart (Sp.map incl) (model G).alg (model A).alg)
  {n N : ℕ} {V : Vertical.Universal G n} {U : TorusCharts.ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : TorusCharts.Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {O : OriginChart G} {s : V.family.Normalized O} {τ : Type} {z : τ → O.R}
  {σ : k →+* ℂ} (C : D.OnCover s z σ)

local notation "N₁" => C.P.Cover B.ring
local notation "R₁" => Localization.Away C.P.d

/-- From the translated cover to the ground period model. -/
def periodProjection : Sp N₁ ⟶ (model A).alg.X :=
  Sp.map (algebraMap R₁ N₁) ≫ principalEmb O C.P.d ≫ a.hom

variable [Algebra F ℂ] {g : ℕ} (q : Origin A g)
  {ι : Type} [Fintype ι] (T : ι → Cut A) (hg : 0 < g) (i : ι)

/-- The growth input for moving discs. It is independent of the
chosen period coordinates, and valid on any smaller ground cut. -/
theorem growth_periodProjection (hi : incl.IsIntegral)
    (hT : a.hom ⁻¹ᵁ (T i).locus ≤ (principalEmb O C.P.d).opensRange) :
    Growth (overPeriod q T hg (periodProjection a C)) := by
  have : IsIntegralHom a.hom := MorphismProperty.of_isPullback a.pb.flip
    (show IsIntegralHom (Sp.map incl) from IsIntegralHom.SpecMap_iff.mpr hi)
  let π : G.sch.left ⟶ (model A).alg.X := a.hom
  have : IsIntegralHom π := ‹IsIntegralHom a.hom›
  exact growth_overPeriod q T hg i _ (integral_on_open π (principalEmb O C.P.d)
    _ (RingHom.finite_algebraMap.mpr (C.P.finite B.ring)) _ (T i).affine hT)

variable [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)

/-- The same cut gives the inputs of `targetEvaluation`. -/
theorem period_inputs (hT : a.hom ⁻¹ᵁ (T i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c : Coordinates A (2 * g)) (l : ℝ) :
    let S := ((Cut.divisors q T hg).sections c).region.domain l
    let x := pointAt hincl a q.lie
    IsOpen S ∧ (∀ v ∈ S, (schemePt (x v)).support ∈ O.emb.opensRange) ∧
      ∀ v ∈ S, chartValue O (x v) C.P.d ≠ 0 := by
  intro S x
  have h (v) (hv : v ∈ S) := principal_value O C.P.d (x v)
    (hT (transported_mem a (base_over hincl) q T hg c hv i))
  exact ⟨Region.open_domain .., fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩

/-- **The period evaluation at a varying embedding** (doubt 4a of
#3672). Over the same translated cover `C`, translated along `σ`, the
evaluation at the transported absolute point for the complex embedding
`algebraMap k ℂ` of `k`, which may be any extension of the ground
embedding. On the period domain its inputs come from the cut alone
(`period_inputs`). -/
def periodEvaluation {Λ : Trace.Basis g}
    (hper : ∀ m x, (model A).exp (base F ℂ) (q.lie (x + period Λ m)) =
      (model A).exp (base F ℂ) (q.lie x))
    (hT : a.hom ⁻¹ᵁ (T i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c : Coordinates A (2 * g)) (l : ℝ) :
    Evaluation C Λ (((Cut.divisors q T hg).sections c).region.domain l) :=
  evaluation hincl a q.lie C hper (period_inputs a C q T hg i hincl hT c l).1
    (period_inputs a C q T hg i hincl hT c l).2.1 (period_inputs a C q T hg i hincl hT c l).2.2

theorem periodEvaluation_u {Λ : Trace.Basis g} (hper) (hT) (c : Coordinates A (2 * g)) (l : ℝ)
    (x : Space g) :
    (periodEvaluation a C q T hg i hincl (Λ := Λ) hper hT c l).u x =
      chartValue O (pointAt hincl a q.lie x) := rfl

theorem periodEvaluation_emb {Λ : Trace.Basis g} (hper) (hT) (c : Coordinates A (2 * g))
    (l : ℝ) : (periodEvaluation a C q T hg i hincl (Λ := Λ) hper hT c l).emb = algebraMap k ℂ :=
  rfl

theorem periodProjection_pt (φ : N₁ →+* ℂ) (v : Space g)
    (hφ : ∀ t, φ (algebraMap R₁ N₁ (algebraMap O.R R₁ t)) =
      chartValue O (pointAt hincl a q.lie v) t)
    (hin : (schemePt (pointAt hincl a q.lie v)).support ∈ O.emb.opensRange) :
    (periodProjection a C).pt (Sp.pt φ) =
      ((model A).exp (base F ℂ) (q.lie v)).val := by
  obtain ⟨f, hf⟩ := (O.exists_point_iff _).mpr hin
  have he : (φ.comp (algebraMap R₁ N₁)).comp (algebraMap O.R R₁) = f.toRingHom := by
    ext t
    exact (hφ t).trans (by rw [← hf, chartValue_point])
  let π : G.sch.left ⟶ (model A).alg.X := a.hom
  change (Sp.map (algebraMap R₁ N₁) ≫ principalEmb O C.P.d ≫ π).pt (Sp.pt φ) = _
  rw [principalEmb, Scheme.pt.pt_comp, Scheme.pt.pt_comp,
    Scheme.pt.pt_comp, Sp.map_pt, Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt, he]
  change π.pt (schemePt (O.point f)) = _
  rw [hf]
  let t := AGp.cartAlong (model A) a
  let y := (model A).exp (base F ℂ) (q.lie v)
  change t.alg.hom.pt (((t.pt (base_over hincl)).symm y).val) = y.val
  rw [← t.pt_val (base_over hincl), AddEquiv.apply_symm_apply]

theorem overPeriod_of_evaluation {Λ : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ S)
    {v₀ : Space g} (hv₀ : v₀ ∈ S) {v : Space g} (hv : v ∈ S)
    (hE : ev.u v = chartValue O (pointAt hincl a q.lie v))
    (c : Coordinates A (2 * g)) {l : ℝ}
    (hdom : v ∈ ((Cut.divisors q T hg).sections c).region.domain l)
    (hT : a.hom ⁻¹ᵁ (T i).locus ≤ (principalEmb O C.P.d).opensRange)
    (φ : N₁ →+* ℂ) (hφ : ∀ r, φ (algebraMap R₁ N₁ r) = ev.ρ hv₀ v r) :
    overPeriod q T hg (periodProjection a C) l φ := by
  refine ⟨c, v, hdom, periodProjection_pt a C q hincl φ v ?_ ?_⟩
  · intro t
    rw [hφ, ev.ρ_algebraMap, ev.site_of_mem hv, hE]
  · exact (principal_value O C.P.d _ (hT (transported_mem a (base_over hincl) q T hg c hdom i))).1

end Projection

namespace BlockModel

open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts MarkedCharts LevelTorsors Polynomial LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
  {n N : ℕ} {V : Vertical.Universal G n} {U : ScalarOpen V.family}
  {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {τ : Type} {z : τ → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] [IsDomain T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀] [Fintype Λ₀] [FiniteDimensional K L]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)
  {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

local notation "Dg" => R.sheetGraph paths frames levels vertices ev hx nWindows

/-- Restrict any point of a lift of the actual joint graph. This
supplies the hypothesis at the argument of `exists_graphDiscs`. -/
theorem overPeriod_graph {F : Type} [Field F] [Algebra F ℂ] [Algebra k ℂ]
    {A₀ : AbVar F} {incl : F →+* k}
    (b : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
    (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
    (o : Origin A₀ g) {ι : Type} [Fintype ι] (V₀ : ι → Cut A₀) (hg : 0 < g) (i : ι)
    (hT : b.hom ⁻¹ᵁ (V₀ i).locus ≤ (principalEmb O C.P.d).opensRange)
    (c₀ : Coordinates A₀ (2 * g)) {l : ℝ} {v : Space g} (hv : v ∈ S)
    (hdom : v ∈ ((Cut.divisors o V₀ hg).sections c₀).region.domain l)
    (hE : ev.u v = chartValue O (pointAt hincl b o.lie v))
    (u : (Dg).D →+* ℂ)
    (hu : ∀ f, u (algebraMap (Dg).R (Dg).D f) = (Dg).ρ v f) :
    overPeriod o V₀ hg (periodProjection b C) l (R.coverReading paths frames levels vertices u) :=
  overPeriod_of_evaluation b C o V₀ hg i hincl ev hx hv hE c₀ hdom hT _
    (R.coverReading_over paths frames levels vertices u hu)

end BlockModel

end SectionConjecture.LogBound.TraceCharts
