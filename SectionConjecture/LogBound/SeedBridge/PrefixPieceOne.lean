import SectionConjecture.LogBound.SeedBridge.AbelianCover
import SectionConjecture.LogBound.SeedBridge.PrefixPieceAlgebra
import SectionConjecture.LogBound.PlaneAnchor.PlaneFieldSpread
import SectionConjecture.LogBound.PlaneAnchor.PlaneDescent
import SectionConjecture.LogBound.PlaneAnchor.CentralInputs
import SectionConjecture.LogBound.PlaneAnchor.MarkInjective
import SectionConjecture.LogBound.PlaneAnchor.CentralCone
import SectionConjecture.LogBound.PeriodFlags.GenericOffOrigin
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# The assembly of piece I of the prefix input

Part of #2920 (piece I of input 1, `Prefix`; C2.16 of #2721). The chain of piece I, on the
layout of the prefix pieces: the plane fibre lives on a principal open `J` of the final chart,
re-anchored at the generic mark of the abelian data of piece IV.

1. Piece IV fixes the abelian model `Y₂` over a number field `F₂` (`exists_abelianPrefix`).
2. Over the generic field `K`, the base change of `Y₂` with the marks `0` and the generic point
   gives the pointed curve and its joined plane configuration (`PlaneSpread.of_field`), which
   descends to every domain reading a finite set `F` of complex numbers as fractions
   (`PlaneSpread.descend`).
3. The elements of `F` are fractions over the monogenic cover of the chart of piece IV adjoining
   a primitive element of the extension of `k(U)` they generate (`exists_abelianPrefix` with the
   numerators and denominators, `AbelianPrefix.cover`); the denominator of the descent is
   inverted (`AbelianPrefix.away`).
4. At the generic mark of the final chart, the descended configuration gives the labelled
   incidence spread over every `J` inverting one function (`PlaneSpread.incidence_pass`), with
   the abelian map into `G`, its two sections and its injectivity on `H¹`
   (`PointedModel.mark_injective`, I.4), and the frames of the three cells (I.5).
5. For piece II the output keeps the descended configuration itself: its plane model, the
   affine node coordinates with their nodal form at the generic mark, and the cartesian squares
   of the incidence spread over it.

The inputs that are not yet in Lean are hypotheses here: see `prefix_piece_one`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor PlaneAnchor.Relative
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open CategoryTheory AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

/-- The three cells of the labelled incidence spread `I` have Betti and de Rham bases of the
same rank at the base mark: the incidence source in degree zero, the reduced cone and the pointed
cone in degree one. These are the bases `b₀, D₀`, `b, D` and `z, B` of `reduced_span`. -/
def _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread.HasFrames {J : Hall}
    (I : IncidenceSpread J) : Prop :=
  ∃ n₀ n₁ n₂ : ℕ,
    Nonempty (Basis (Fin n₀) ℚ ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HB (J.seat (J.loc J.zero)) ℚ 0)) ∧
    Nonempty (Basis (Fin n₀) J.A ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HN 0)) ∧
    Nonempty (Basis (Fin n₁) ℚ ((cone I.cone).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₁) J.A ((cone I.cone).HN 1)) ∧
    Nonempty (Basis (Fin n₂) ℚ ((pointsCell I.P I.Q).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₂) J.A ((pointsCell I.P I.Q).HN 1))

/-- The conclusions of `PlaneSpread.incidence_pass` for a labelled incidence spread `I` over `J`
and a plane configuration `S` over `H`, along a pass `p : J → H`: the curve, the line and the
plane image of `I` are cartesian over those of `S`, compatibly with the sections, the two maps to
the plane and the labelled branches; the self-nodes and the other attachments are one copy of the
base for each label of `S`. -/
def _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.IncidenceLinks
    {H J : Hall} {x : H.A →+* ℂ} (S : PlaneSpread H.A x) (p : Pass J H) (I : IncidenceSpread J)
    (c : SFT.Cart (Sp.map p.ψ) I.C S.C) (l : SFT.Cart (Sp.map p.ψ) I.J S.L)
    (z : SFT.Cart (Sp.map p.ψ) I.Z S.Z) (eo : S.o → (SFT.base (Sp J.A) ⟶ I.O))
    (ea : S.a → (SFT.base (Sp J.A) ⟶ I.A)) : Prop :=
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.P S.P ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm c I.Q S.Q ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jP S.jP ∧
  (SFT.Cart.base (Sp.map p.ψ)).Comm l I.jQ S.jQ ∧
  c.Comm z (I.c ≫ I.π) S.φ ∧ l.Comm z (I.l ≫ I.π) S.ℓ ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.o, (SFT.base (Sp J.A)).pt x => (eo q.1).an x q.2)) ∧
  (∀ x : (Sp J.A).pt ℂ, Function.Bijective
    (fun q : Σ _ : S.a, (SFT.base (Sp J.A)).pt x => (ea q.1).an x q.2)) ∧
  (∀ b e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (eo e ≫ I.r b) (S.r b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm c (ea e ≫ I.b) (S.b e)) ∧
  (∀ e, (SFT.Cart.base (Sp.map p.ψ)).Comm l (ea e ≫ I.k) (S.k e))

/-- `PlaneSpread.incidence_pass` in terms of `IncidenceLinks`. -/
theorem _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.incidence_links
    {H : Hall} {s : H.Mark} (S : PlaneSpread H.A (H.loc s).toRingHom) :
    ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
      IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea :=
  S.incidence_pass

/-- The nodal form does not depend on the order of the nodes. -/
theorem _root_.SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.NodalForm.comp
    {d : ℕ} {N N' : Type} {a : PlaneEquation.Terms d → ℂ} {v : N → Fin 3 → ℂ}
    (h : PlaneEquation.NodalForm a v) (σ : N' → N) (hσ : Function.Surjective σ) :
    PlaneEquation.NodalForm a (v ∘ σ) where
  monic := h.monic
  infinity := h.infinity
  affine e := h.affine (σ e)
  node e := h.node (σ e)
  off x y h₀ h₁ h₂ := by
    obtain ⟨e, he⟩ := h.off x y h₀ h₁ h₂
    obtain ⟨e', rfl⟩ := hσ e
    exact ⟨e', he⟩

theorem labelMap_surjective {o a o' a' : Type} (eo : o ≃ o') (ea : a ≃ a') :
    Function.Surjective (labelMap eo ea) := by
  rintro (((e | e) | e) | e)
  · exact ⟨Sum.inl (Sum.inl (Sum.inl (eo.symm e))), by simp [labelMap]⟩
  · exact ⟨Sum.inl (Sum.inl (Sum.inr (ea.symm e))), by simp [labelMap]⟩
  · exact ⟨Sum.inl (Sum.inr e), rfl⟩
  · exact ⟨Sum.inr e, rfl⟩

/-- Two morphisms out of `Spec R` over a separated base agree if they agree at one complex
point `x` of `R` that is injective (the generic point is schematically dense). -/
theorem spec_ext_of_injective {R : Type} [CommRing R] {Y B : Scheme.{0}} (π : Y ⟶ B)
    [IsSeparated π] {f g : Sp R ⟶ Y} (w : f ≫ π = g ≫ π) (x : R →+* ℂ)
    (hx : Function.Injective x) (e : Sp.map x ≫ f = Sp.map x ≫ g) : f = g := by
  have : IsSchemeTheoreticallyDominant (Sp.map x) := dense_specMap (CommRingCat.ofHom x) hx
  exact ext_of_dense π w (Sp.map x) e

/-- The zero of a group scheme moves along every map of points. -/
theorem AGp.zero_hom_map {S : Scheme.{0}} (G : AGp S) {R R' : Type} [CommRing R] [CommRing R']
    {s : S.pt R} {s' : S.pt R'} (φ : R →+* R') (h : s.map φ = s') :
    Sp.map φ ≫ (0 : G.pt s).val.hom = (0 : G.pt s').val.hom := by
  have := congrArg (fun y : G.pt s' => y.val.hom) (map_zero (G.map φ h))
  rw [← this]
  rfl

theorem AGp.zero_hom_congr {S : Scheme.{0}} (G : AGp S) {R : Type} [CommRing R]
    {s s' : S.pt R} (h : s = s') : (0 : G.pt s).val.hom = (0 : G.pt s').val.hom := by
  subst h
  rfl

/-- The chain of squares from the fibre of the descended configuration to the point of `Y`:
the two complex fibres `D` and `DY` of the descent, the map of the configuration over the node
field and the pointed model. -/
theorem fibre_chain {C : Type*} [Category C]
    {pC pW pE pK SW SE D DY YW YE Y X MC : C}
    (a : pC ⟶ pW) (σ₂ : pW ⟶ SW) (j₂ : SW ⟶ YW) (yw : YW ⟶ Y)
    (σD : pC ⟶ D) (cD : D ⟶ SW) (kD : D ⟶ DY) (cY : DY ⟶ YW) (bY : DY ⟶ YE) (ye : YE ⟶ Y)
    (bD : D ⟶ SE) (j₀ : SE ⟶ YE) (cX : YE ⟶ X) (bX : X ⟶ Y) (σ₀ : pE ⟶ SE) (ε : pC ⟶ pE)
    (cM : SE ⟶ MC) (f : MC ⟶ X) (m : pK ⟶ MC) (κ : pE ⟶ pK) (ℓ : pC ⟶ pK)
    (h1 : σD ≫ cD = a ≫ σ₂) (h2 : kD ≫ cY = cD ≫ j₂) (h3 : cY ≫ yw = bY ≫ ye)
    (h4 : kD ≫ bY = bD ≫ j₀) (h5 : σD ≫ bD = ε ≫ σ₀) (h6 : cX ≫ bX = ye)
    (h7 : j₀ ≫ cX = cM ≫ f) (h8 : σ₀ ≫ cM = κ ≫ m) (h9 : ε ≫ κ = ℓ) :
    a ≫ σ₂ ≫ j₂ ≫ yw = ℓ ≫ m ≫ f ≫ bX := by
  have e1 : a ≫ σ₂ ≫ j₂ ≫ yw = σD ≫ kD ≫ bY ≫ ye := by
    rw [← h3, ← reassoc_of% h1, reassoc_of% h2]
  rw [e1, reassoc_of% h4, reassoc_of% h5, ← h6, reassoc_of% h7, reassoc_of% h8,
    reassoc_of% h9]

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} {U : ScalarOpen V.family}
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

local notation "h₀" => n + AGp.dim (model Gav)

set_option maxHeartbeats 400000 in
/-- **The assembly of piece I** (C2.16 of #2721; trperiod 1098–1102 and 1145–1155, trmark
95–107). Let `K` be algebraically closed (the algebraic closure of `k(U)` in `ℂ`), so that the
node field of the plane projection is `K` itself and the cover of piece IV keeps the generic
field. Then there are a chart `S` with the abelian data `P` of the prefix and, at the generic
mark `s` of `P`:
* a plane configuration `S₂` over `S` (C2.16) with its plane model `a` of degree `d ≥ 3`, the
  affine coordinates `ν` of its labelled nodes, and the nodal form of `a` and `ν` at `s`
  (the inputs of piece II);
* a function `r` on `S` not vanishing at `s`,
such that over every chart `J` with a pass `p` to `S` sending its base mark to `s` and inverting
`r` there are:
* the labelled incidence spread `I`, cartesian over `S₂` along `p` (`IncidenceLinks`);
* the abelian map `j` of its curve into `G`, sending `P` to the origin and `Q` to the section
  of `P` pulled along `p`;
* the injectivity of `j` on `H¹` at the base mark (I.4);
* the frames of the three cells (I.5).
These are the inputs of `reduced_span` on `J`, apart from the abelian frame. The consumer may
invert further functions (such as the denominator of `nodal_restriction`) by taking `p` to
invert their product with `r`.

The open inputs are the hypotheses:
* `conn`: an abelian variety over a number field has path connected complex points;
* `rdim`, `hdim`: the abelian variety of piece IV has relative dimension `AGp.dim` at every point,
  and this dimension is positive;
* `frames`: `PlaneSpread.incidence_pass` together with the frames of the three cells of the
  incidence spread (`incidence_frames` applied on the cartesian pullback of the spread). -/
theorem prefix_piece_one [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hp : 0 < h₀)
    (conn : ∀ (F : IntermediateField ℚ ℂ) (Y : AGp (Sp F)), Y.AbVar →
      PathConnectedSpace (Y.alg.pt (Sp.pt F.val.toRingHom)))
    (rdim : ∀ x, (model Gav).alg.π.rdim x = AGp.dim (model Gav)) (hdim : 0 < AGp.dim (model Gav))
    (frames : ∀ {H : Hall} {s : H.Mark} (S : PlaneSpread H.A (H.loc s).toRingHom),
      ∃ r : H.A, H.loc s r ≠ 0 ∧ ∀ (J : Hall) (p : Pass J H), p.lift J.zero = s →
        IsUnit (p.ψ r) → ∃ I c l z eo ea, S.IncidenceLinks p I c l z eo ea ∧ I.HasFrames) :
    ∃ (E₀ : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E₀) (S : Jacobi.AffineChart E₀)
      (G : AGp (Sp S.H.E)) (Ev : G.VecExt) (ι₀ : Sp k ⟶ Sp S.H.E)
      (cartG : Cart ι₀ (model Gav) G) (cart : Cart ι₀ V.E.total Ev.total)
      (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart),
      Complex.I ∈ E₀ ∧
      ∃ (S₂ : PlaneSpread S.H.A (S.H.loc (P.p₀.lift P.D₀.zero)).toRingHom) (d : ℕ)
        (a : PlaneEquation.Terms d → S.H.A) (m : S₂.Z ≅ (PlaneEquation.model a).sft)
        (ν : ((S₂.o ⊕ S₂.a) ⊕ Unit) ⊕ Unit → Fin 3 → S.H.A),
        3 ≤ d ∧
        PlaneEquation.NodalForm ((S.H.loc (P.p₀.lift P.D₀.zero)).toRingHom ∘ a)
          (fun e => (S.H.loc (P.p₀.lift P.D₀.zero)).toRingHom ∘ ν e) ∧
        (∀ (t : (Sp S.H.A).pt ℂ) e w, PSpace.Rep ((PlaneEquation.model a).incl ((m.hom.an t)
          (planeNode S₂.φ S₂.ℓ S₂.r S₂.b S₂.k S₂.Q S₂.P S₂.jQ S₂.jP e w)))
          (fun i => t.toRingHom (ν e i))) ∧
        ∃ r : S.H.A, S.H.loc (P.p₀.lift P.D₀.zero) r ≠ 0 ∧
          ∀ (J : Jacobi.AffineChart E₀) (p : Pass J.H S.H),
            p.lift J.H.zero = P.p₀.lift P.D₀.zero → IsUnit (p.ψ r) →
            ∃ (I : IncidenceSpread J.H) (c : SFT.Cart (Sp.map p.ψ) I.C S₂.C)
              (l : SFT.Cart (Sp.map p.ψ) I.J S₂.L) (z : SFT.Cart (Sp.map p.ψ) I.Z S₂.Z)
              (eo : S₂.o → (SFT.base (Sp J.H.A) ⟶ I.O))
              (ea : S₂.a → (SFT.base (Sp J.H.A) ⟶ I.A)) (j : I.C ⟶ overHall (H := J.H) G),
              S₂.IncidenceLinks p I c l z eo ea ∧
              I.P ≫ j = sectionOf (H := J.H) G 0 ∧
              I.Q ≫ j = sectionOf (H := J.H) G
                (G.map p.ψ (chart_pt_map p.toHom) (Ev.p.pt _ P.Z)) ∧
              Function.Injective (Betti.pullH ℚ (j.an (J.H.seat (J.H.loc J.H.zero))) 1) ∧
              I.HasFrames := by
  classical
  -- 1. Piece IV fixes the abelian model `Y₂` over `F₂` before the chart.
  obtain ⟨F₂, hF₂, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, hIV⟩ := exists_abelianPrefix (K := K) o hh hinj hp
  -- 2. The pointed abelian variety over the generic field, as a base change of `Y₂`.
  let j₂ : F₂ →+* k := Sp.pre u₂
  let _ : Algebra F₂ K := ((algebraMap k K).comp j₂).toAlgebra
  let X : SchFT K := (model Gav).alg.baseChange (Sp.map (algebraMap k K))
  let cXk : SFT.Cart (Sp.map (algebraMap k K)) X (model Gav).alg := SFT.cart _ _
  have hu : Sp.map (algebraMap k K) ≫ u₂ = Sp.map (algebraMap F₂ K) := by
    rw [show algebraMap F₂ K = (algebraMap k K).comp j₂ from rfl, Sp.map_comp, Sp.map_pre]
  let bX : SFT.Cart (Sp.map (algebraMap F₂ K)) X Y₂.alg := (cXk.comp a₂.alg).cast hu
  have hAb := model_abVar Gav
  have : Smooth (model Gav).alg.π := hAb.smooth
  have : IsProjective (model Gav).alg.π := hAb.projective
  have : Smooth X.π := cXk.smooth_π
  have : IsProjective X.π := IsProjective.of_isPullback cXk.pb inferInstance
  have hj₂ : (algebraMap k ℂ).comp j₂ = algebraMap F₂ ℂ := by
    have h := hu₂
    rw [← Sp.map_pre u₂] at h
    change (Sp.map j₂).pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap F₂ ℂ) at h
    rw [Sp.map_pt, Sp.toRingHom_pt] at h
    have := congrArg Scheme.pt.toRingHom h
    rwa [Sp.toRingHom_pt, Sp.toRingHom_pt] at this
  have hseat : (Sp.map (algebraMap F₂ K)).pt (Sp.pt (algebraMap K ℂ)) =
      Sp.pt F₂.val.toRingHom := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    congr 1
    rw [show algebraMap F₂ K = (algebraMap k K).comp j₂ from rfl, ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq, hj₂]
    rfl
  have := conn F₂ Y₂ hY₂
  have : PathConnectedSpace (X.pt (Sp.pt (algebraMap K ℂ))) :=
    (bX.ptHomeo hseat).symm.pathConnectedSpace
  -- the two marks: the origin and the generic point
  let p₀ : X.ratPt := cXk.ratEquiv.symm ((model Gav).rawEquiv _ 0)
  let q₀ : X.ratPt := cXk.ratEquiv.symm ((model Gav).rawEquiv _ (V.E.p.pt _ (U.generic K)))
  have hpq : p₀ ≠ q₀ := fun h => U.generic_ne_zero hh hinj hdim
    (((model Gav).rawEquiv _).injective (cXk.ratEquiv.symm.injective h)).symm
  have hm : ∀ x, X.π.rdim x = AGp.dim (model Gav) := fun x => (cXk.rdim_π x).trans (rdim _)
  obtain ⟨M, E, finE, S₀, cM, cX, j₀, d, a₀, m₀, ν₀, hcomm, hXc, hPM, hQM, hν, hν1, hd, hN⟩ :=
    PlaneSpread.of_field (E₀ := F₂) Y₂.alg X bX (AGp.dim (model Gav)) hm hdim hpq (n := 7) le_rfl
  let _ : Algebra F₂ E := ((algebraMap K E).comp (algebraMap F₂ K)).toAlgebra
  obtain ⟨Fs, hdesc⟩ := PlaneSpread.descend S₀ Y₂.alg j₀ a₀ m₀ ν₀ hν
  -- 3. The node field is `K`, so the elements of `Fs` are generic values.
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := E)
  choose cF hcF using fun f : Fs => hbij.2 f.1
  let R₀ := MvPolynomial (Fin n) U.C.R
  have := U.domain o
  let tF := U.toField hh hinj
  have htF : Function.Injective tF := U.toField_injective_of_injective hh hinj
  have : IsDomain (Localization.Away U.h) := htF.isDomain _
  have halg : ∀ f, ∃ q : Polynomial (Localization.Away U.h), q ≠ 0 ∧ (q.map tF).eval (cF f) = 0 := by
    intro f
    obtain ⟨q', hq', hq'0⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R₀) (cF f)
    have hloc : Function.Injective (algebraMap R₀ (Localization.Away U.h)) :=
      IsLocalization.injective (Localization.Away U.h)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hh)
    refine ⟨q'.map (algebraMap R₀ (Localization.Away U.h)),
      (Polynomial.map_ne_zero_iff hloc).mpr hq', ?_⟩
    have e : tF.comp (algebraMap R₀ (Localization.Away U.h)) = algebraMap R₀ K :=
      RingHom.ext fun a => U.toField_algebraMap hh hinj a
    rw [Polynomial.map_map, e, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hq'0
  obtain ⟨θ, f₀, hf₀, hirr, hθ, hrep⟩ := exists_monogenic tF htF cF halg
  choose bF NF aF hbF habF using hrep
  -- the numerators, denominators and coefficients that the chart must contain
  let cs : Finset (Localization.Away U.h) :=
    ((Finset.range (f₀.natDegree + 1)).image f₀.coeff ∪ Finset.univ.image bF) ∪
      Finset.univ.biUnion fun f => (Finset.range (NF f)).image (aF f)
  -- 4. The chart of piece IV containing them, and its monogenic cover.
  obtain ⟨E₀, finE₀, S, G, Ev, ι₀, cartG, cart, P, -, hI, hcs, hB, hF₂E₀, cG, cE, hcG, hcE⟩ :=
    hIV ⊥ cs
  choose v hv using hcs
  let w : Localization.Away U.h → S.A := fun c => if hc : c ∈ cs then v c hc else 0
  have hw : ∀ c ∈ cs, P.ι (w c) = tF c := fun c hc => by simp only [w, hc]; exact hv c hc
  let fS : Polynomial S.A := ∑ i ∈ Finset.range (f₀.natDegree + 1),
    Polynomial.monomial i (w (f₀.coeff i))
  have hfS : fS.map P.ι = f₀.map tF := by
    ext i
    simp only [fS, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Polynomial.coeff_map, Finset.sum_ite_eq',
      Finset.mem_range]
    split_ifs with hi
    · exact hw _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi))))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hsepS : (fS.map P.ι).Separable := by
    rw [hfS]
    exact separable_map_of_irreducible tF htF f₀ hirr
  obtain ⟨aB, bB, δ₀, hδ₀, hbez⟩ := exists_bezout P.ι P.inj fS hsepS
  have hx : Polynomial.aeval θ (fS.map P.ι) = 0 := by
    rw [hfS, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self,
      Polynomial.map_id]
    exact hθ
  have hg : Polynomial.aeval θ ((Polynomial.C δ₀).map P.ι) ≠ 0 := by
    rw [Polynomial.map_C, Polynomial.aeval_C]
    exact fun h0 => hδ₀ (P.inj ((by simpa using h0 : P.ι δ₀ = 0).trans (map_zero _).symm))
  obtain ⟨S₁, c₁, hc₁, r₁, P₁, hy₁, hι₁, hZ₁, hr₁, hfr₁, hgr₁, hrep₁⟩ :=
    P.cover hB f₀ hf₀ hirr fS (Polynomial.C δ₀) hfS ⟨aB, bB, 1, by rw [pow_one]; exact hbez⟩
      (L := K) hinj θ hx hg
  -- 5. The descent to the cover, read at its generic mark.
  let _ : Algebra F₂ S₁.A :=
    ((algebraMap E₀ S₁.A).comp (IntermediateField.inclusion hF₂E₀).toRingHom).toAlgebra
  let x₁ : S₁.A →+* ℂ := (algebraMap K ℂ).comp P₁.ι
  have hx₁ : Function.Injective x₁ := (algebraMap K ℂ).injective.comp P₁.inj
  have hconst : ∀ c : F₂, x₁ (algebraMap F₂ S₁.A c) =
      E.val.toRingHom (algebraMap F₂ E c) := fun c => by
    change algebraMap K ℂ (P₁.ι (algebraMap E₀ S₁.A (IntermediateField.inclusion hF₂E₀ c))) =
      algebraMap K ℂ (algebraMap k K (j₂ c))
    rw [P₁.read_const, ← IsScalarTower.algebraMap_apply k K ℂ, ← RingHom.comp_apply, hj₂]
    rfl
  have hread : ∀ c ∈ cs, x₁ (c₁.ψ (w c)) = algebraMap K ℂ (tF c) := fun c hc => by
    change algebraMap K ℂ (P₁.ι (c₁.ψ (w c))) = _
    rw [hι₁, hw c hc]
    rfl
  have hfrac : ∀ f ∈ Fs, ∃ u δ : S₁.A, x₁ δ ≠ 0 ∧ x₁ u = E.val.toRingHom f * x₁ δ := by
    intro f hf
    let ff : Fs := ⟨f, hf⟩
    have hb : bF ff ∈ cs := Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    have ha : ∀ j ∈ Finset.range (NF ff), aF ff j ∈ cs := fun j hj =>
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨ff, Finset.mem_univ _, Finset.mem_image_of_mem _ hj⟩)
    refine ⟨∑ j ∈ Finset.range (NF ff), c₁.ψ (w (aF ff j)) * r₁ ^ j, c₁.ψ (w (bF ff)), ?_, ?_⟩
    · rw [hread _ hb]
      exact fun h0 => hbF ff ((algebraMap K ℂ).injective (h0.trans (map_zero _).symm))
    · have hf' : E.val.toRingHom f = algebraMap K ℂ (cF ff) := by
        rw [show f = (ff : E) from rfl, ← hcF ff]
        rfl
      rw [hread _ hb, hf', ← map_mul, habF ff, map_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, map_pow, hread _ (ha j hj), map_mul, map_pow]
      congr 2
      change algebraMap K ℂ (P₁.ι r₁) = _
      rw [hr₁]
  obtain ⟨δ, hδ, hdesc₁⟩ := hdesc S₁.A x₁ hx₁ hconst hfrac
  -- 6. Invert the denominator of the descent; the final chart, read at its generic mark.
  have hδ0 : δ ≠ 0 := fun h0 => hδ (by rw [h0, map_zero])
  let W := (Jacobi.AffineChart.away hδ0).some
  obtain ⟨P₂, hy₂, hι₂, hZ₂⟩ := P₁.away W
  let s₂ := P₂.p₀.lift P₂.D₀.zero
  have read₂ (b : W.U.A) : algebraMap K ℂ (P₂.ι b) = W.U.H.eval s₂ b := by
    have eval₀ : (algebraMap P₂.F₀ ℂ).comp (P₂.D₀.val.comp P₂.p₀.ψ) = W.U.H.eval s₂ := by
      rw [P₂.p₀.eval_lift, ← P₂.D₀.embed_comp]
      rfl
    rw [← P₂.read, P₂.hσ, ← eval₀]
    rfl
  let _ : Algebra F₂ W.U.A :=
    ((algebraMap E₀ W.U.A).comp (IntermediateField.inclusion hF₂E₀).toRingHom).toAlgebra
  let gW : S₁.A →ₐ[F₂] W.U.A :=
    { W.loc.ψ with
      commutes' := fun c => by
        change W.loc.ψ (algebraMap E₀ S₁.A _) = algebraMap E₀ W.U.A _
        exact (W.loc.comm _).trans (congrArg _ (Subtype.ext rfl)) }
  let x₂ : W.U.A →+* ℂ := (W.U.H.loc s₂).toRingHom
  have hx₂ : ∀ b, x₂ b = algebraMap K ℂ (P₂.ι b) := fun b => (read₂ b).symm
  have hcomp : x₂.comp gW.toRingHom = x₁ := RingHom.ext fun a => by
    change x₂ (W.loc.ψ a) = algebraMap K ℂ (P₁.ι a)
    rw [hx₂, hι₂]
  have hunit : IsUnit (gW δ) := by
    let _ := W.loc.ψ.toAlgebra
    have := W.inlet.away
    exact IsLocalization.Away.algebraMap_isUnit δ
  have hx₂inj : Function.Injective x₂ := by
    intro a b e
    rw [hx₂, hx₂] at e
    exact P₂.inj ((algebraMap K ℂ).injective e)
  obtain ⟨S₂, eo, ea, j₂', a₂', m₂', ν₂, D, DY, cD, bD, cY, bY, kD, PD, QD, hcD, hbD, hYc, hPD₁,
    hPD₂, hQD₁, hQD₂, ha₂', hν₂, hrep₂⟩ := hdesc₁ W.U.A gW x₂ hcomp hunit hx₂inj
  -- 7. The data of piece II: affine node coordinates over the chart.
  have hδx : x₂ (gW δ) = x₁ δ := by rw [← hcomp]; rfl
  let u₀ := hunit.unit
  have hu₀ : x₂ (gW δ) * x₂ (↑u₀⁻¹ : W.U.A) = 1 := by
    rw [← map_mul, show gW δ = (u₀ : W.U.A) from hunit.unit_spec.symm, Units.mul_inv, map_one]
  let ν : ((S₂.o ⊕ S₂.a) ⊕ Unit) ⊕ Unit → Fin 3 → W.U.A := fun e i => gW (ν₂ e i) * ↑u₀⁻¹
  have hxν : ∀ e i, x₂ (ν e i) = E.val.toRingHom (ν₀ (labelMap eo ea e) i) := fun e i => by
    change x₂ (gW (ν₂ e i) * ↑u₀⁻¹) = _
    rw [map_mul, show x₂ (gW (ν₂ e i)) = x₁ (ν₂ e i) by rw [← hcomp]; rfl, hν₂, ← hδx,
      mul_assoc, hu₀, mul_one]
  have hNW : PlaneEquation.NodalForm (x₂ ∘ a₂') (fun e => x₂ ∘ ν e) := by
    have e1 : x₂ ∘ a₂' = E.val.toRingHom ∘ a₀ := funext ha₂'
    have e2 : (fun e => x₂ ∘ ν e) = (fun e => E.val.toRingHom ∘ ν₀ e) ∘ labelMap eo ea :=
      funext fun e => funext fun i => hxν e i
    rw [e1, e2]
    exact hN.comp _ (labelMap_surjective eo ea)
  have hrepν : ∀ (t : (Sp W.U.A).pt ℂ) e w, PSpace.Rep ((PlaneEquation.model a₂').incl
      ((m₂'.hom.an t) (planeNode S₂.φ S₂.ℓ S₂.r S₂.b S₂.k S₂.Q S₂.P S₂.jQ S₂.jP e w)))
      (fun i => t.toRingHom (ν e i)) := by
    intro t e w
    convert (hrep₂ t e w).unit_smul (Units.map t.toRingHom.toMonoidHom u₀⁻¹) using 1
    funext i
    change t.toRingHom (gW (ν₂ e i) * ↑u₀⁻¹) = t.toRingHom ↑u₀⁻¹ * t.toRingHom (gW (ν₂ e i))
    rw [map_mul, mul_comm]
  -- 8. The two sections of the descended configuration, read in `Y₂` (by the generic point).
  let Yw := Y₂.alg.cart (Sp.map (algebraMap F₂ W.U.A))
  have : IsProper Y₂.alg.π := hY₂.proper
  have eσ : Sp.map E.val.toRingHom ≫ Sp.map (algebraMap K E) = Sp.map (algebraMap K ℂ) := by
    rw [← Sp.map_comp]
    rfl
  have hF₂ : x₂.comp (algebraMap F₂ W.U.A) = (algebraMap K ℂ).comp (algebraMap F₂ K) :=
    RingHom.ext fun c => by
      change x₂ (algebraMap F₂ W.U.A c) = _
      rw [← gW.commutes c]
      change (x₂.comp gW.toRingHom) (algebraMap F₂ S₁.A c) = _
      rw [hcomp, hconst]
      rfl
  have hcz : ∀ {R : Type} [CommRing R] (s : (Sp S.H.E).pt R),
      (0 : G.pt s).val.hom ≫ cG.alg.hom =
        (0 : Y₂.pt ((Sp.map (IntermediateField.inclusion hF₂E₀).toRingHom).pt s)).val.hom :=
    fun s => congrArg (fun z => AGp.pt.val z |>.hom) (map_zero (cG.pt (s := s) rfl))
  have haz : ∀ {R : Type} [CommRing R] (s : (Sp k).pt R),
      (0 : (model Gav).pt s).val.hom ≫ a₂.alg.hom = (0 : Y₂.pt (u₂.pt s)).val.hom :=
    fun s => congrArg (fun z => AGp.pt.val z |>.hom) (map_zero (a₂.pt (s := s) rfl))
  have hsec₀ : ∀ (y : (model Gav).pt (Sp.pt (algebraMap k K))),
      (cXk.ratEquiv.symm ((model Gav).rawEquiv _ y)).val.hom ≫ bX.hom =
        y.val.hom ≫ a₂.alg.hom := fun y => by
    change _ ≫ (cXk.hom ≫ a₂.alg.hom) = _
    rw [← Category.assoc]
    exact congrArg (· ≫ a₂.alg.hom)
      (congrArg (fun z => z.val.hom) (cXk.ratEquiv.apply_symm_apply _))
  have hover : ∀ (σ : SFT.base (Sp W.U.A) ⟶ S₂.C),
      (σ.hom ≫ j₂'.hom ≫ Yw.hom) ≫ Y₂.alg.π = Sp.map (algebraMap F₂ W.U.A) := fun σ => by
    simp only [Category.assoc, SFT.Cart.over, SFT.Hom.over_assoc]
    exact Category.id_comp _
  have hoverG : ∀ (y : G.pt (Sp.pt (algebraMap W.U.H.E W.U.H.A))),
      (y.val.hom ≫ cG.alg.hom) ≫ Y₂.alg.π = Sp.map (algebraMap F₂ W.U.A) := fun y => by
    rw [Category.assoc, SFT.Cart.over, ← Category.assoc,
      show y.val.hom ≫ G.alg.π = Sp.map (algebraMap E₀ W.U.A) from
        congrArg Scheme.pt.hom (AGp.pt.property y), ← Sp.map_comp]
    rfl
  have hPW : S₂.P.hom ≫ j₂'.hom ≫ Yw.hom =
      (0 : G.pt (Sp.pt (algebraMap W.U.H.E W.U.H.A))).val.hom ≫ cG.alg.hom := by
    refine spec_ext_of_injective Y₂.alg.π ((hover _).trans (hoverG _).symm) x₂ hx₂inj ?_
    rw [fibre_chain (Sp.map x₂) S₂.P.hom j₂'.hom Yw.hom PD.hom cD.hom kD.hom cY.hom bY.hom
      (Y₂.alg.cart (Sp.map (algebraMap F₂ E))).hom bD.hom j₀.hom cX.hom bX.hom S₀.P.hom
      (Sp.map E.val.toRingHom) cM.hom M.f.hom (M.C.sectionEquiv M.P).hom
      (Sp.map (algebraMap K E)) (Sp.map (algebraMap K ℂ)) hPD₁ hcD hYc hbD hPD₂ hXc hcomm hPM eσ,
      ← Category.assoc (M.C.sectionEquiv M.P).hom,
      show (M.C.sectionEquiv M.P).hom ≫ M.f.hom = p₀.val.hom from
        congrArg (fun z => z.val.hom) M.left,
      hsec₀, haz, AGp.zero_hom_map Y₂ (algebraMap K ℂ) rfl, ← Category.assoc,
      AGp.zero_hom_map G x₂ rfl, hcz]
    refine AGp.zero_hom_congr Y₂ (Scheme.pt.ext ?_)
    change Sp.map (algebraMap K ℂ) ≫ Sp.map (algebraMap k K) ≫ u₂ =
      (Sp.map x₂ ≫ Sp.map (algebraMap E₀ W.U.A)) ≫ Sp.map _
    rw [hu, ← Sp.map_comp, Category.assoc, ← Sp.map_comp, ← Sp.map_comp]
    exact congrArg Sp.map hF₂.symm
  have hQW : S₂.Q.hom ≫ j₂'.hom ≫ Yw.hom = (Ev.p.pt _ P₂.Z).val.hom ≫ cG.alg.hom := by
    refine spec_ext_of_injective Y₂.alg.π ((hover _).trans (hoverG _).symm) x₂ hx₂inj ?_
    rw [fibre_chain (Sp.map x₂) S₂.Q.hom j₂'.hom Yw.hom QD.hom cD.hom kD.hom cY.hom bY.hom
      (Y₂.alg.cart (Sp.map (algebraMap F₂ E))).hom bD.hom j₀.hom cX.hom bX.hom S₀.Q.hom
      (Sp.map E.val.toRingHom) cM.hom M.f.hom (M.C.sectionEquiv M.Q).hom
      (Sp.map (algebraMap K E)) (Sp.map (algebraMap K ℂ)) hQD₁ hcD hYc hbD hQD₂ hXc hcomm hQM eσ,
      ← Category.assoc (M.C.sectionEquiv M.Q).hom,
      show (M.C.sectionEquiv M.Q).hom ≫ M.f.hom = q₀.val.hom from
        congrArg (fun z => z.val.hom) M.right, hsec₀]
    have hZ := congrArg (fun z => AGp.pt.val z |>.hom) P₂.hgen
    change Sp.map x₂ ≫ P₂.Z.val.hom =
      (Sp.map (algebraMap K ℂ) ≫ (U.generic K).val.hom) ≫ cart.alg.hom at hZ
    rw [← congrArg Scheme.pt.hom (AGp.alg_val V.E.p (U.generic K)),
      ← congrArg Scheme.pt.hom (AGp.alg_val Ev.p P₂.Z), Scheme.pt.hom_pt, Scheme.pt.hom_pt]
    rw [← hcG, Category.assoc P₂.Z.val.hom, ← Category.assoc (Sp.map x₂), hZ]
    simp only [Category.assoc]
    rw [← P₂.comm.alg.eq_assoc]
  -- 9. The incidence spread with its frames over every `J` (C2.16, I.3, I.5).
  obtain ⟨r, hr, hfr⟩ := frames (H := W.U.H) (s := s₂) S₂
  refine ⟨E₀, finE₀, W.U, G, Ev, ι₀, cartG, cart, P₂, hI, S₂, d, a₂', m₂', ν, hd, hNW, hrepν,
    r, hr, ?_⟩
  intro J p hps hpu
  obtain ⟨I, cIC, lI, zI, eoI, eaI, hL, hFr⟩ := hfr J.H p hps hpu
  -- 10. The abelian map: the curve of `I` and `G` over `J` are cartesian over those over `W`.
  have eG : Sp.map p.ψ ≫ Sp.map (algebraMap F₂ W.U.A) =
      toE J.H ≫ Sp.map (IntermediateField.inclusion hF₂E₀).toRingHom := by
    rw [← Sp.map_comp, toE, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun c =>
      (p.comm _).trans (congrArg _ (Subtype.ext rfl)))
  let bG : SFT.Cart (Sp.map p.ψ) (overHall (H := J.H) G)
      (Y₂.alg.baseChange (Sp.map (algebraMap F₂ W.U.A))) :=
    PlaneSpread.Descent.cancel ((G.alg.cart (toE J.H)).comp cG.alg) Yw eG
  let j : I.C ⟶ overHall (H := J.H) G := cIC.liftMap bG j₂'
  have hsec : ∀ (σ : SFT.base (Sp J.H.A) ⟶ I.C) (σ₂ : SFT.base (Sp W.U.A) ⟶ S₂.C)
      (y : G.pt (Sp.pt (algebraMap W.U.H.E W.U.H.A))),
      (SFT.Cart.base (Sp.map p.ψ)).Comm cIC σ σ₂ →
      σ₂.hom ≫ j₂'.hom ≫ Yw.hom = y.val.hom ≫ cG.alg.hom →
      σ ≫ j = sectionOf (H := J.H) G (G.map p.ψ (chart_pt_map p.toHom) y) := by
    intro σ σ₂ y hσ hy
    apply bG.hom_ext
    apply Yw.pb.hom_ext
    · have hl : (σ ≫ j).hom ≫ bG.hom ≫ Yw.hom = Sp.map p.ψ ≫ y.val.hom ≫ cG.alg.hom := by
        rw [SFT.comp_hom, Category.assoc, SFT.Cart.liftMap_hom_assoc, ← Category.assoc σ.hom,
          hσ.eq, SFT.Cart.base_hom, Category.assoc, hy]
      have hs : (sectionOf (H := J.H) G (G.map p.ψ (chart_pt_map p.toHom) y)).hom ≫
          bG.hom ≫ Yw.hom = Sp.map p.ψ ≫ y.val.hom ≫ cG.alg.hom := by
        rw [PlaneSpread.Descent.cancel_hom ((G.alg.cart (toE J.H)).comp cG.alg) Yw eG,
          SFT.Cart.comp_hom, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ cG.alg.hom) (Limits.pullback.lift_fst _ _ _)
      simpa only [Category.assoc] using hl.trans hs.symm
    · simp only [Category.assoc, SFT.Cart.over, SFT.Hom.over_assoc]
  -- 11. I.4: the fibre link at the base mark of `J`.
  let φ := (J.H.loc J.H.zero).toRingHom
  have eφ : Sp.map φ ≫ Sp.map p.ψ = Sp.map x₂ := by
    rw [← Sp.map_comp]
    congr 1
    ext b
    change J.H.loc J.H.zero (p.ψ b) = W.U.H.loc s₂ b
    rw [show s₂ = p.lift J.H.zero from hps.symm, p.loc_lift, Hom.pt_apply]
  let aD := PlaneSpread.Descent.cancel cD cIC eφ
  let aY := PlaneSpread.Descent.cancel cY bG eφ
  have haD : aD.Comm aY kD j := PlaneSpread.Descent.comm_cancel aD aY
    (PlaneSpread.Descent.cancel_hom _ _ _) (PlaneSpread.Descent.cancel_hom _ _ _) hcD
    (cIC.comm_liftMap bG j₂')
  have hinjI := (PointedModel.mark_injective M (algebraMap K ℂ) φ rfl j aD
    ((bD.comp cM).cast eσ) aY ((bY.comp cX).cast eσ) kD haD ((hbD.trans hcomm).cast eσ)).1
  have hPJ := hsec I.P S₂.P 0 hL.1 hPW
  rw [map_zero] at hPJ
  exact ⟨I, cIC, lI, zI, eoI, eaI, j, hL, hPJ, hsec I.Q S₂.Q _ hL.2.1 hQW, hinjI, hFr⟩

end SectionConjecture.LogBound.SeedBridge
