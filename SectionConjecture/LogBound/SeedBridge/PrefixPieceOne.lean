import SectionConjecture.LogBound.SeedBridge.AbelianCover
import SectionConjecture.LogBound.SeedBridge.PrefixPieceAlgebra
import SectionConjecture.LogBound.PlaneAnchor.PlaneFieldSpread
import SectionConjecture.LogBound.PlaneAnchor.PlaneDescent
import SectionConjecture.LogBound.PlaneAnchor.CentralInputs
import SectionConjecture.LogBound.PlaneAnchor.MarkInjective
import SectionConjecture.LogBound.PlaneAnchor.CentralCone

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
def _root_.SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread.HasFrames {J : Hall} (I : IncidenceSpread J) : Prop :=
  ∃ n₀ n₁ n₂ : ℕ,
    Nonempty (Basis (Fin n₀) ℚ ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HB (J.seat (J.loc J.zero)) ℚ 0)) ∧
    Nonempty (Basis (Fin n₀) J.A ((((single I.O).plus (single I.A)).plus
      (single (SFT.base (Sp J.A)))).HN 0)) ∧
    Nonempty (Basis (Fin n₁) ℚ ((cone I.cone).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₁) J.A ((cone I.cone).HN 1)) ∧
    Nonempty (Basis (Fin n₂) ℚ ((pointsCell I.P I.Q).HB (J.seat (J.loc J.zero)) ℚ 1)) ∧
    Nonempty (Basis (Fin n₂) J.A ((pointsCell I.P I.Q).HN 1))

variable [Tangent.Current] [GeometricPeriods.Tin]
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
field. Then there are a chart `S` with the abelian data `P` of the prefix, and a function `r`
on `S` not vanishing at the generic mark `s` of `P`, such that over every chart `J` with a pass
`p` to `S` sending its base mark to `s` and inverting `r` there are:
* the labelled incidence spread `I` (C2.16);
* the abelian map `j` of its curve into `G`, sending `P` to the origin and `Q` to the section
  of `P` pulled along `p`;
* the injectivity of `j` on `H¹` at the base mark (I.4);
* the frames of the three cells (I.5).
These are the inputs of `reduced_span` on `J`, apart from the abelian frame.

The open inputs are the hypotheses:
* `conn`: an abelian variety over a number field has path connected complex points;
* `gen_ne`: the generic point of `U` does not lie over the origin of the abelian variety;
* `sec_ext`: two sections of a separated scheme over a domain that agree at one injective
  complex point are equal;
* `frames`: every labelled incidence spread has, after inverting one function, a pullback with
  the frames of its three cells (`incidence_frames` on the cartesian pullback of the spread). -/
theorem prefix_piece_one [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hp : 0 < h₀)
    (conn : ∀ (F : IntermediateField ℚ ℂ) (Y : AGp (Sp F)), Y.AbVar →
      PathConnectedSpace (Y.alg.pt (Sp.pt F.val.toRingHom)))
    (rdim : ∀ x, (model Gav).alg.π.rdim x = AGp.dim (model Gav)) (hdim : 0 < AGp.dim (model Gav))
    (gen_ne : V.E.p.pt _ (U.generic K) ≠ 0)
    (sec_ext : ∀ {R : Type} [CommRing R] [IsDomain R] (x : R →+* ℂ), Function.Injective x →
      ∀ {X : SchFT R} [IsSeparated X.π] (a b : SFT.base (Sp R) ⟶ X),
        a.an (Sp.pt x) = b.an (Sp.pt x) → a = b)
    (frames : ∀ {H : Hall} (I : IncidenceSpread H), ∃ r : H.A, H.loc H.zero r ≠ 0 ∧
      ∀ (J : Hall) (f : Pass J H), f.Pointed → IsUnit (f.ψ r) →
        ∃ (I' : IncidenceSpread J) (c : SFT.Cart (Sp.map f.ψ) I'.C I.C),
          (SFT.Cart.base (Sp.map f.ψ)).Comm c I'.P I.P ∧
          (SFT.Cart.base (Sp.map f.ψ)).Comm c I'.Q I.Q ∧ I'.HasFrames) :
    ∃ (E₀ : IntermediateField ℚ ℂ) (_ : FiniteDimensional ℚ E₀) (S : Jacobi.AffineChart E₀)
      (G : AGp (Sp S.H.E)) (Ev : G.VecExt) (ι₀ : Sp k ⟶ Sp S.H.E)
      (cartG : Cart ι₀ (model Gav) G) (cart : Cart ι₀ V.E.total Ev.total)
      (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart),
      Complex.I ∈ E₀ ∧
      ∃ r : S.A, S.H.loc (P.p₀.lift P.D₀.zero) r ≠ 0 ∧
        ∀ (J : Jacobi.AffineChart E₀) (p : Pass J.H S.H),
          p.lift J.H.zero = P.p₀.lift P.D₀.zero → p.Principal → IsUnit (p.ψ r) →
          ∃ (I : IncidenceSpread J.H) (j : I.C ⟶ overHall (H := J.H) G),
            I.P ≫ j = sectionOf (H := J.H) G 0 ∧
            I.Q ≫ j = sectionOf (H := J.H) G (G.map p.ψ (chart_pt_map p.toHom) (Ev.p.pt _ P.Z)) ∧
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
  have hpq : p₀ ≠ q₀ := fun h => gen_ne
    (((model Gav).rawEquiv _).injective (cXk.ratEquiv.symm.injective h)).symm
  have hm : ∀ x, X.π.rdim x = AGp.dim (model Gav) := fun x => (cXk.rdim_π x).trans (rdim _)
  obtain ⟨M, E, finE, S₀, cM, cX, j₀, d, a₀, m₀, ν₀, hcomm, hPM, hQM, hν, hν1, hd, hN⟩ :=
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
  obtain ⟨S₂, eo, ea, j₂', a₂', m₂', ν₂, D, DY, cD, bD, cY, bY, kD, PD, QD, hcD, hbD, hPD₁, hPD₂,
    hQD₁, hQD₂, ha₂', hν₂, hrep₂⟩ := hdesc₁ W.U.A gW x₂ hcomp hunit hx₂inj
  -- 7. The labelled incidence spread at the generic mark (C2.16, I.3).
  obtain ⟨r, hr, hinc⟩ := PlaneSpread.incidence_pass (H := W.U.H) (s := s₂) S₂
  -- 8. One more inlet at the generic mark carries the frames (I.5).
  obtain ⟨J₁, f₁, hf₁, hf₁s⟩ := Pass.inlet_mark s₂ r hr
  have hu₁ : IsUnit (f₁.ψ r) := by
    let _ := f₁.ψ.toAlgebra
    have := hf₁.away
    exact IsLocalization.Away.algebraMap_isUnit r
  obtain ⟨I₁, cC₁, cL₁, cZ₁, eo₁, ea₁, hP₁, hQ₁, -, -, -, -, -, -, -, -, -⟩ :=
    hinc J₁ f₁ hf₁s hu₁
  obtain ⟨t₁, ht₁, hfr₁⟩ := frames I₁
  obtain ⟨m₁, a₁, ha₁⟩ : ∃ (m : ℕ) (a : W.U.A), t₁ * f₁.ψ r ^ m = f₁.ψ a := by
    let _ := f₁.ψ.toAlgebra
    have := hf₁.away
    exact IsLocalization.Away.surj r t₁
  refine ⟨E₀, finE₀, W.U, G, Ev, ι₀, cartG, cart, P₂, hI, r * a₁, ?_, ?_⟩
  · have key : ∀ b, W.U.H.loc s₂ b = J₁.loc J₁.zero (f₁.ψ b) := fun b => by
      rw [← hf₁s, f₁.loc_lift, Hom.pt_apply]
    intro h0
    rw [key, map_mul, map_mul, ← ha₁, map_mul, map_pow] at h0
    have hr' : J₁.loc J₁.zero (f₁.ψ r) ≠ 0 := by rw [← key]; exact hr
    rcases mul_eq_zero.mp h0 with h | h
    · exact hr' h
    · rcases mul_eq_zero.mp h with h | h
      · exact ht₁ h
      · exact hr' (pow_eq_zero_iff'.mp h).1
  intro J p hps hpP hpu
  have hpr : IsUnit (p.ψ r) := isUnit_of_mul_isUnit_left (by rwa [← map_mul])
  obtain ⟨g, hg0, hgp⟩ := Pass.factor_at hf₁ p J.H.zero J₁.zero (hf₁s.trans hps.symm) hpr
  subst hgp
  have hgu : IsUnit (g.ψ t₁) := by
    have h1 : IsUnit (g.ψ (f₁.ψ a₁)) := by
      have : IsUnit (g.ψ (f₁.ψ r) * g.ψ (f₁.ψ a₁)) := by
        rw [← map_mul, ← map_mul]
        exact hpu
      exact isUnit_of_mul_isUnit_right this
    rw [← ha₁, map_mul] at h1
    exact isUnit_of_mul_isUnit_left h1
  obtain ⟨I, cI, hPI, hQI, hFr⟩ := hfr₁ J.H g hg0 hgu
  -- 9. The abelian map: the curve of `I` and `G` over `J` are cartesian over those over `W`.
  let cIC : SFT.Cart (Sp.map (f₁.comp g).ψ) I.C S₂.C :=
    (cI.comp cC₁).cast (by rw [← Sp.map_comp]; rfl)
  have eG : Sp.map (f₁.comp g).ψ ≫ Sp.map (algebraMap F₂ W.U.A) =
      toE J.H ≫ Sp.map (IntermediateField.inclusion hF₂E₀).toRingHom := by
    rw [← Sp.map_comp, toE, ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext fun c =>
      ((f₁.comp g).comm _).trans (congrArg _ (Subtype.ext rfl)))
  let bG : SFT.Cart (Sp.map (f₁.comp g).ψ) (overHall (H := J.H) G)
      (Y₂.alg.baseChange (Sp.map (algebraMap F₂ W.U.A))) :=
    PlaneSpread.Descent.cancel ((G.alg.cart (toE J.H)).comp cG.alg)
      (Y₂.alg.cart (Sp.map (algebraMap F₂ W.U.A))) eG
  let j : I.C ⟶ overHall (H := J.H) G := cIC.liftMap bG j₂'
  -- 10. I.4: the fibre link at the base mark of `J`.
  let φ := (J.H.loc J.H.zero).toRingHom
  have eφ : Sp.map φ ≫ Sp.map (f₁.comp g).ψ = Sp.map x₂ := by
    rw [← Sp.map_comp]
    congr 1
    ext b
    change J.H.loc J.H.zero ((f₁.comp g).ψ b) = W.U.H.loc s₂ b
    rw [show s₂ = (f₁.comp g).lift J.H.zero from hps.symm, (f₁.comp g).loc_lift, Hom.pt_apply]
  let aD := PlaneSpread.Descent.cancel cD cIC eφ
  let aY := PlaneSpread.Descent.cancel cY bG eφ
  have haD : aD.Comm aY kD j := PlaneSpread.Descent.comm_cancel aD aY
    (PlaneSpread.Descent.cancel_hom _ _ _) (PlaneSpread.Descent.cancel_hom _ _ _) hcD
    (cIC.comm_liftMap bG j₂')
  have eσ : Sp.map E.val.toRingHom ≫ Sp.map (algebraMap K E) = Sp.map (algebraMap K ℂ) := by
    rw [← Sp.map_comp]
    rfl
  have hinjI := (PointedModel.mark_injective M (algebraMap K ℂ) φ rfl j aD
    ((bD.comp cM).cast eσ) aY ((bY.comp cX).cast eσ) kD haD ((hbD.trans hcomm).cast eσ)).1
  refine ⟨I, j, ?_, ?_, hinjI, hFr⟩
  · sorry
  · sorry

end SectionConjecture.LogBound.SeedBridge
