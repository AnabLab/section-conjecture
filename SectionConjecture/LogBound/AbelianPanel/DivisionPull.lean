import SectionConjecture.LogBound.AbelianPanel.IntegralCalibration
import SectionConjecture.LogBound.AbelianPanel.Naturality
import OAI.NumberTheory.Transcendence.MixedTate.AV.XCellBetti
import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual

/-!
# Multiplication on two marked points in a fixed Betti fibre

For #2720, relativepaths 23–53. The boundary has positive reading on the path from zero to the marked point.
The top row is therefore read by subtracting the reference path from the
image of the division path. The resulting loop has logarithm N L_D − L_Y.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell AGp

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

open SFT Betti

variable {S : Scheme.{0}} {s : S.pt ℂ} {R : Type} [CommRing R]

variable {G : AGp S} [ExpTheory] [PreconnectedSpace (G.pt s)]

/-- Multiplication acts on absolute degree-one Betti cohomology by N,
including for integral coefficients. -/
theorem pullB_nsmul (N : ℕ) (a : (single G.alg).HB s R 1) :
    pullB s R 1 (singleMap (N • 𝟙 G).alg) a = N • a := by
  apply (G.bettiRule s).Z.injective
  apply LinearMap.ext
  intro v
  have hv : (N • 𝟙 G).dZ s v = N • v := by
    apply Subtype.ext
    change (N • 𝟙 G).d s v.val = N • v.val
    rw [d_nsmul, d_id, LinearMap.smul_apply, LinearMap.id_apply]
  rw [bettiRule_comm (s := s) (N • 𝟙 G) a v, hv, map_nsmul, map_nsmul,
    LinearMap.smul_apply]

end SectionConjecture.LogBound.AbelianPanel.TwoMarks

namespace SectionConjecture.LogBound.AbelianPanel

open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

private lemma pullN_square {K : Type} [CommRing K] {A B C D : Cell (SchFT K)}
    {i : A ⟶ B} {j : B ⟶ D} {f : A ⟶ C} {g : C ⟶ D} (e : i ≫ j = f ≫ g) (a : D.HN 1) :
    pullN 1 i (pullN 1 j a) = pullN 1 f (pullN 1 g a) := by
  change (pull (Geo.N K) i).H 1 ((pull (Geo.N K) j).H 1 a) =
    (pull (Geo.N K) f).H 1 ((pull (Geo.N K) g).H 1 a)
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.comp_H, ← Cx.comp_H,
    ← pull_comp, ← pull_comp, e]

variable {H : Hall} {G : AGp (Sp H.E)} (E : G.VecExt) (N : ℕ)
    (D : E.total.pt (Sp.pt (algebraMap H.E H.A)))

private lemma division_project :
    E.p ≫ (N • 𝟙 G) = (N • 𝟙 E.total) ≫ E.p := by
  rw [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

private lemma division_section :
    sectionOf G (E.p.pt _ D) ≫ (N • 𝟙 G).alg.baseChange (toE H) =
      sectionOf G (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) := by
  rw [section_map]
  exact congrArg (sectionOf G) (AGp.congr_pt (division_project E N) D)

/-- Multiplication under the two marked sections of the abelian quotient. -/
def divisionMap : relative (E.p.pt _ D) ⟶ relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) :=
  onSections (section_zero (N • 𝟙 G)) (division_section E N D)

private lemma baseChange_nsmul_id :
    (N • 𝟙 G).baseChange (toE H) = N • 𝟙 (G.baseChange (toE H)) := by
  induction N with
  | zero => simp
  | succ n ih => rw [succ_nsmul, AGp.baseChange_add, ih, AGp.baseChange_id, succ_nsmul]

/-- On the actual Hall, the pullback on the absolute quotient is also N. -/
theorem division_restrictB [ExpTheory] (h : G.Good) (v : H.Mark) {R : Type} [CommRing R]
    (a : (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).HB (H.seat (H.loc v)) R 1) :
    pullB (H.seat (H.loc v)) R 1
        (inCone (difference (sectionOf G 0) (sectionOf G (E.p.pt _ D))))
        (pullB (H.seat (H.loc v)) R 1 (divisionMap E N D) a) =
      N • pullB (H.seat (H.loc v)) R 1
        (inCone (difference (sectionOf G 0) (sectionOf G (E.p.pt _ ((N • 𝟙 E.total).pt _ D))))) a := by
  have := (h.of_cart (G.cart (toE H))).connected (H.seat (H.loc v))
  unfold divisionMap onSections pullB
  rw [← pullS_comp_apply, inCone_coneMap, pullS_comp_apply,
    ← AGp.baseChange_alg, baseChange_nsmul_id]
  exact TwoMarks.pullB_nsmul (G := G.baseChange (toE H)) (s := H.seat (H.loc v)) N _

/-- Lift multiplication to the vector extension before pulling back forms. -/
theorem division_extension_square :
    extensionMap E D ≫ divisionMap E N D =
      onSections (section_zero (N • 𝟙 E.total)) (section_map (N • 𝟙 E.total) D) ≫
        extensionMap E ((N • 𝟙 E.total).pt _ D) := by
  have comm : E.p.alg.baseChange (toE H) ≫ (N • 𝟙 G).alg.baseChange (toE H) =
      (N • 𝟙 E.total).alg.baseChange (toE H) ≫ E.p.alg.baseChange (toE H) := by
    rw [← SFT.baseChange_comp, ← SFT.baseChange_comp, ← AGp.comp_alg, ← AGp.comp_alg,
      division_project]
  unfold extensionMap divisionMap onSections
  simp only [coneMap_comp, Category.id_comp, ← singleMap_comp, comm]

variable (ℓ : Module.Dual H.E E.total.ratLie)
    (a : (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).HN 1)
    (ha : pullN 1 (extensionMap E ((N • 𝟙 E.total).pt _ D)) a =
      relativeInvariant ℓ ((N • 𝟙 E.total).pt _ D))

include ha in
/-- The calibrated de Rham lift pulls back to the invariant differential
given by precomposition with the differential of multiplication. -/
theorem division_calibration :
    pullN 1 (extensionMap E D) (pullN 1 (divisionMap E N D) a) =
      relativeInvariant (ℓ.comp ((N • 𝟙 E.total).d _)) D := by
  rw [pullN_square (division_extension_square E N D), ha]
  exact pull_relativeInvariant (N • 𝟙 E.total) ℓ D

include ha in
/-- The period of the pulled-back lift on the division path is N times
its value on the chosen logarithm. No injectivity of the hall evaluation
or of the relative projection to the extension is required. -/
theorem logRead_division_period [ExpTheory] (h : G.AbVar) (hb : E.total.Balanced (base H))
    (v : H.Mark) (z : E.total.Lie (base H)) (hz : E.total.exp (base H) z = atMark E.total D v) :
    logRead E D v z hz ℂ
        ((relative (E.p.pt _ D)).periodN (H.eval v) 1 (pullN 1 (divisionMap E N D) a)) =
      N • extendDual (base H) ℓ z := by
  refine (logRead_period E D v z hz h hb (ℓ.comp ((N • 𝟙 E.total).d _))
    _ (division_calibration E N D ℓ a ha)).trans ?_
  rw [extendDual_d, LinearMap.comp_apply, AGp.d_nsmul, AGp.d_id,
    LinearMap.smul_apply, LinearMap.id_apply, map_nsmul]

section Read

variable [ExpTheory] (v : H.Mark) (z : E.total.Lie (base H))
    (hz : E.total.exp (base H) z = atMark E.total D v)

local notation "t₁" => H.seat (H.loc v)

/-- The path functional on the target of multiplication, ready to apply
to the period identity at the given mark. -/
def divisionRead (R : Type) [CommRing R] :
    (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).HB t₁ R 1 →ₗ[R] R :=
  (logRead E D v z hz R).comp (pullB t₁ R 1 (divisionMap E N D))

lemma divisionRead_cast (x : (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).HB t₁ ℚ 1) :
    divisionRead E N D v z hz ℂ ((relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).coeffB t₁ 1 (algebraMap ℚ ℂ) x) =
      (divisionRead E N D v z hz ℚ x : ℂ) := by
  simp only [divisionRead, LinearMap.comp_apply, ← coeffB_pullB]
  exact TwoMarks.reading_cast (extensionMap E D) (fieldAlong D (H.eval v))
    (logRoute v D z hz) _

lemma divisionRead_unit :
    divisionRead E N D v z hz ℚ
      (boundaryB (sectionOf G 0) (sectionOf G (E.p.pt _ ((N • 𝟙 E.total).pt _ D))) t₁
        (unitB t₁ ℚ 1)) = 1 := by
  rw [divisionRead, LinearMap.comp_apply, divisionMap, boundaryB, pullB_boundary]
  exact logRead_unit E D v z hz

lemma divisionRead_period (φ : Module.Dual H.E E.total.ratLie)
    (b : (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).HN 1)
    (hc : pullN 1 (extensionMap E ((N • 𝟙 E.total).pt _ D)) b =
      relativeInvariant φ ((N • 𝟙 E.total).pt _ D))
    (h : G.AbVar) (hb : E.total.Balanced (base H)) :
    divisionRead E N D v z hz ℂ ((relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))).periodN (H.eval v) 1 b) =
      N • extendDual (base H) φ z := by
  have := Geo.Comparison.assembled
  refine Eq.trans ?_ (logRead_division_period E N D φ b hc h hb v z hz)
  exact congrArg (logRead E D v z hz ℂ)
    (GeometricFamilies.period_pull (divisionMap E N D) (H.eval v) b).symm

end Read

end SectionConjecture.LogBound.AbelianPanel
