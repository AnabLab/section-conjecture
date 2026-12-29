import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.CurveAnchor.Paired
import SectionConjecture.LogBound.CurveAnchor.HomComparison

/-!
# A fixed line for the auxiliary Legendre system

At the unit-one point of the common multiplier chart, the corrected
transport on the kernel of the residue is a character. Pull its inverse
back to the Legendre line by the constant map and twist the auxiliary
coefficient and its panel together. This gives the required arithmetic
invariant while retaining the complex periods and shifts. We make no
triviality assertion for the character of the original geometric family.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic

open Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LegendreFamily CurveAnchor.Legendre
open scoped Topology unitInterval

local notation "ψ" => algebraMap ℚ ℚ_[2]

variable {D U : Hall} {x : D.Pt}

/-- A continuous dyadic character at a face point, in transport order. -/
structure CuspChar {D : Hall} (x : D.Pt) where
  val : D.Route x x → ℤ_[2]ˣ
  cont : Continuous val
  one : val (.refl _) = 1
  trans : ∀ p q, val (p.trans q) = val q * val p

def CuspChar.trivial (x : D.Pt) : CuspChar x where
  val _ := 1
  cont := continuous_const
  one := rfl
  trans _ _ := (one_mul 1).symm

def CuspChar.scalar (χ : CuspChar x) (r : D.Route x x) : ℚ_[2] :=
  algebraMap ℤ_[2] ℚ_[2] (χ.val r).val

lemma CuspChar.scalar_refl (χ : CuspChar x) : χ.scalar (.refl _) = 1 := by
  rw [scalar, χ.one, Units.val_one, map_one]

lemma CuspChar.scalar_ne_zero (χ : CuspChar x) (r : D.Route x x) : χ.scalar r ≠ 0 :=
  ((χ.val r).isUnit.map (algebraMap ℤ_[2] ℚ_[2])).ne_zero

lemma CuspChar.scalar_trans (χ : CuspChar x) (p q : D.Route x x) :
    χ.scalar (p.trans q) = χ.scalar q * χ.scalar p := by
  simp only [scalar, χ.trans, Units.val_mul, map_mul]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {Z : Panel 2 (line E).H Ix} {R : Coeff (line E).H Ix}
    {F : CurveAnchor.Legendre.Frame Z}
    {e : Edge D.A U.A} {f : Pass U (line E).H} {C : Coordinate e f}

/-- Choose a nonzero column of F.N, using Frame.ne_zero. Since F.N has
square zero in dimension two this column spans the kernel also over ℚ₂.
Endpoint.cyclo preserves this line. Read the eigenvalue in one nonzero
coordinate and apply Corrected.continuous_tr and Corrected.tr_trans.
For the unit assertion move the eigenvector back by Q.B⁻¹. An integral
matrix and its integral inverse preserve the maximum norm. -/
theorem kernel_character (integral : Z.Integral) (Q : Endpoint C F x) :
    ∃ (j : Ix → ℚ) (χ : CuspChar x), j ≠ 0 ∧ F.N *ᵥ j = 0 ∧
      ∀ p, (Q.tr Q p).val *ᵥ (ψ ∘ j) = χ.scalar p • (ψ ∘ j) := by
  sorry

omit [Current] in
/-- Evaluate the unit torus at its rational point one, before applying
the structural embedding into any base. -/
private theorem face_one (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E] :
    ∃ a : (CurveAnchor.Legendre.chart E).D.A →+* E,
      (∀ c, a (algebraMap E (CurveAnchor.Legendre.chart E).face.A c) = c) ∧
      ∀ i, a ((CurveAnchor.Legendre.chart E).face.X i) = 1 := by
  let B := CurveAnchor.Legendre.chart E
  have h : IsUnit (B.face.poly.eval₂ (RingHom.id E) (fun _ => 1)) := by
    simp [B, CurveAnchor.Legendre.chart, Transport.BoundaryPair.face, Transport.splice]
  exact ⟨B.face.lift _ _ h, B.face.lift_base _ _ h, B.face.lift_X _ _ h⟩

omit [Current] [FiniteDimensional ℚ E] in
private lemma on_constants {H J : Hall} (x : H.Pt) (y : J.Pt)
    (b : Hom H J) (h : b.pt x = y) (k : E ≤ H.E) (a : J.A →+* E)
    (ha : (algebraMap E ℂ).comp a = y.toRingHom)
    (hb : b.ψ = (Plain.fieldHom H k).comp a) (p : H.Route x x) :
    b.send h h p = Tangent.send a ha ha
      (Tangent.send (Plain.fieldHom H k) (x := x.toRingHom) (y := x.toRingHom)
        (show x.toRingHom.comp (Plain.fieldHom H k) = algebraMap E ℂ from
          RingHom.ext fun r => x.commutes (IntermediateField.inclusion k r))
        (RingHom.ext fun r => x.commutes (IntermediateField.inclusion k r)) p) := by
  erw [Tangent.send_send]
  exact send_congr hb (congrArg (forget J) h) (congrArg (forget J) h) _ _ p

omit [Current] in
private lemma by_tide {u : E →+* ℂ} {p q : Tangent.Route u u}
    (h : tide p = tide q) : p = q := by
  have : Algebra.Etale ℚ E := lid_etale
  exact injective_send (R := ℚ) (B := E) (x := rat_pt) (y := rat_pt)
    (Subsingleton.elim ..) (Subsingleton.elim ..) h

/-- A face coordinate equal to one carries only the arithmetic route on E.
The resulting comparison holds for all up routes simultaneously. -/
theorem over_one (C : Coordinate e f) (hC : e.base C.u = 1) (le : E ≤ D.E)
    (a : MarkedRay U e x.toRingHom) (M : Common E) :
    ∃ (m : M.Map C) (j : Hom (line E).H (CurveAnchor.Legendre.chart E).D)
      (hj : ∀ u, j.pt u = m.g.pt x),
      j.send (hj _) (hj _) (f.sendLift (a.lift 1) (a.lift 1) a.inertia) = .refl _ ∧
      ∀ p : D.Route x x, j.send (hj _) (hj _)
        (f.sendLift (a.lift 1) (a.lift 1) (a.up a p)) = m.g.send rfl rfl p := by
  obtain ⟨m⟩ := C.map_exists le (C.face_algebra le) M
  obtain ⟨v,hc,hX⟩ := face_one E
  let B := CurveAnchor.Legendre.chart E
  have hm : m.g.ψ = (Plain.fieldHom D le).comp v := by
    apply B.face.ext_ring
    · intro c
      rw [RingHom.comp_apply, hc]
      exact m.g.comm c
    rintro ⟨⟩
    rw [RingHom.comp_apply, hX, map_one]
    have eq := m.unitD
    change m.g.ψ (B.base.ψ (B.X (some ()))) = e.base C.u at eq
    rw [B.base_X, hC] at eq
    exact eq
  let j : Hom (line E).H B.D :=
    { «ψ» := (Plain.fieldHom (line E).H (le_refl E)).comp v
      le := le_refl E
      comm := fun c => by rw [RingHom.comp_apply, hc]; rfl }
  have hv : (algebraMap E ℂ).comp v = (m.g.pt x).toRingHom := by
    apply RingHom.ext
    intro t
    change _ = x (m.g.ψ t)
    rw [hm, RingHom.comp_apply, RingHom.comp_apply]
    exact (x.commutes (IntermediateField.inclusion le (v t))).symm
  have hj (u) : j.pt u = m.g.pt x := by
    ext t
    change u (algebraMap E (line E).H.A (v t)) = (m.g.pt x).toRingHom t
    rw [← hv, RingHom.comp_apply, u.commutes]
  refine ⟨m,j,hj,?_,?_⟩
  · erw [on_constants _ _ j (hj _) (le_refl E) v hv rfl]
    refine Eq.trans (congrArg (Tangent.send v hv hv)
      (by_tide (q := .refl _) ?_)) (Tangent.send_refl ..)
    erw [tide_send]
    refine (tide_send f.ψ (congrArg (forget _) (f.loc_lift _).symm)
      (congrArg (forget _) (f.loc_lift _).symm) a.inertia).trans ?_
    refine (Edge.tide_up (H := D) (J := U) (x := x) (y := x) (u := U.loc (a.lift 1))
      (v := U.loc (a.lift 1)) a.runs (a.runs.turn 1) (.refl _)).trans ?_
    unfold tide
    erw [Tangent.send_refl, Tangent.send_refl]
  · intro p
    erw [on_constants _ _ j (hj _) (le_refl E) v hv rfl,
      on_constants _ _ m.g rfl le v hv hm]
    apply congrArg (Tangent.send v hv hv)
    apply by_tide
    refine (tide_send ..).trans (Eq.trans ?_ (tide_send ..).symm)
    refine (tide_send f.ψ (congrArg (forget _) (f.loc_lift _).symm)
      (congrArg (forget _) (f.loc_lift _).symm) (a.up a p)).trans ?_
    exact Edge.tide_up (H := D) (J := U) (x := x) (y := x) (u := U.loc (a.lift 1))
      (v := U.loc (a.lift 1)) a.runs a.runs p

omit [Current] in
/-- A map that is constant on points sends the route of a topological path to the constant route. -/
private lemma send_sail_const {H J : Hall} {y : J.Pt} (b : Hom H J) (hb : ∀ u, b.pt u = y)
    {u v : H.Pt} (p : Path.Homotopic.Quotient u v) :
    b.send (hb u) (hb v) (H.sail p) = .refl _ := by
  have := etaleAnFacts
  have h : p.map (.const _ y) = .refl y := by
    induction p using Path.Homotopic.Quotient.ind
    rfl
  refine (Curves.Paths.mapEtalePath_arch (g := H.seat) (i := J.seat.comp (.const _ y)) _
    (fun z => b.seatOfEq (hb z)) p).trans ?_
  rw [← Arch.path_map, h]
  exact J.sail_refl

/-- Multiply the arithmetic transport by the scalar of the inverse
character using scalarPadic. This action commutes with all matrices.
A constant map on points kills sails and sends docks to identities,
so the rational shifts work unchanged. Retain the integral lifts by
multiplication by an integral scalar unit. Keep the de Rham connection,
the two pairings, grading and periods when rebuilding Spec. -/
theorem twist (br : BettiBranches Z) (leg : IsLegendre Z) (spec : LegendreFamily.Spec R)
    (per : R.P = Z.P) (ar : R.toArithmeticSystem = Z.toArithmeticSystem)
    (j : Hom (line E).H D) (hj : ∀ u, j.pt u = x) (χ : CuspChar x) :
    ∃ (Z' : Panel 2 (line E).H Ix) (R' : Coeff (line E).H Ix),
      BettiBranches Z' ∧ IsLegendre Z' ∧ LegendreFamily.Spec R' ∧ R'.P = Z'.P ∧
      R'.toArithmeticSystem = Z'.toArithmeticSystem ∧ Z'.P = Z.P ∧ Z'.shift = Z.shift ∧
      R'.omega = R.omega ∧ R'.J = R.J ∧ R'.B = R.B ∧ R'.c = R.c ∧
      ∀ s t p, (R'.tr s t p).val =
        (χ.scalar (j.send (hj _) (hj _) p))⁻¹ • (Z.tr s t p).val := by
  obtain ⟨V, w, grade, P, B, J, c, ω⟩ := R
  obtain rfl : V = Z.toArithmeticSystem := ar
  let u {s t : (line E).H.Mark} (p : (line E).H.Route ((line E).H.loc s) ((line E).H.loc t)) :=
    (χ.val (j.send (hj _) (hj _) p))⁻¹
  let A : ArithmeticSystem 2 (line E).H Ix :=
    { shift := Z.shift
      tr := fun s t p => scalarPadic Ix (u p) * Z.tr s t p
      continuous_tr := fun s t => (continuous_scalarPadic.comp
        (χ.cont.comp (j.continuous_send _ _)).inv).mul (Z.continuous_tr s t)
      tr_sail := fun s t q => by
        simp only [u, send_sail_const, χ.one, inv_one, map_one, one_mul, Z.tr_sail]
      tr_dock := fun s t e => by
        simp only [u, j.send_dock, Hall.dock_rfl, χ.one, inv_one, map_one, one_mul, Z.tr_dock]
      tr_trans := fun s t v p q => by
        have hu : u (p.trans q) = u q * u p := by
          simp only [u, j.send_trans _ (hj _), χ.trans, mul_inv]
        have comm : scalarPadic Ix (u p) * Z.tr t v q = Z.tr t v q * scalarPadic Ix (u p) := by
          apply Units.ext
          rw [Units.val_mul, Units.val_mul, scalarPadic_val, Matrix.smul_mul, Matrix.mul_smul,
            one_mul, mul_one]
        rw [Z.tr_trans s t, hu, map_mul, mul_assoc, ← mul_assoc _ (Z.tr t v q), comm, mul_assoc,
          ← mul_assoc] }
  have integral : A.Integral := fun s t p => by
    obtain ⟨g, hg⟩ := leg.integral s t p
    exact ⟨GeneralLinearGroup.scalar Ix (u p) * g, by rw [map_mul, hg]; rfl⟩
  refine ⟨{ Z with toArithmeticSystem := A }, ⟨A, w, grade, P, B, J, c, ω⟩, br,
    { leg with
      sound := ⟨leg.sound.cont, leg.sound.fits, fun i => (leg.sound.alg i).imp fun _ h =>
        ⟨h.idem, h.flag⟩, leg.sound.griff⟩
      integral := integral },
    { spec with good := { spec.good with integral := integral } },
    per, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s t p => ?_⟩
  change (scalarPadic Ix (u p) * Z.tr s t p).val = _
  rw [Units.val_mul, scalarPadic_val, Matrix.smul_mul, one_mul, map_units_inv]
  rfl

/-- Undo the one change of marking Q.B. The loop becomes 1 - N₂ and
the character cancels on every up route. Both equations use Q.a. -/
theorem undo (Q : Endpoint C F x) (R' : Coeff (line E).H Ix) (j : Ix → ℚ)
    (hj : j ≠ 0) (ker : F.N *ᵥ j = 0)
    (c : D.Route x x → ℚ_[2]) (hc : ∀ p, c p ≠ 0)
    (read : ∀ p, (Q.tr Q p).val *ᵥ (ψ ∘ j) = c p • (ψ ∘ j))
    (fixed : ((R'.pull f).tr _ _ Q.a.inertia).val =
      ((Z.toArithmeticSystem.pull f).tr _ _ Q.a.inertia).val)
    (up : ∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val =
      (c p)⁻¹ • ((Z.toArithmeticSystem.pull f).tr _ _ (Q.a.up Q.a p)).val) :
    ∃ v : Ix → ℚ, v ≠ 0 ∧
      ((R'.pull f).tr _ _ Q.a.inertia).val *ᵥ (ψ ∘ v) = ψ ∘ v ∧
      ∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val *ᵥ (ψ ∘ v) = ψ ∘ v := by
  let v := Q.B⁻¹.val *ᵥ j
  let b := GeneralLinearGroup.map ψ Q.B
  have hv : v ≠ 0 := by
    intro eq
    apply hj
    simpa only [v, mulVec_mulVec, Units.mul_inv, one_mulVec, mulVec_zero] using
      congrArg (Q.B.val *ᵥ ·) eq
  have back : ψ ∘ v = b⁻¹.val *ᵥ (ψ ∘ j) :=
    funext ((ψ).map_mulVec Q.B⁻¹.val j)
  have conj (T : GL Ix ℚ_[2]) (z : ℚ_[2])
      (h : (b * T * b⁻¹).val *ᵥ (ψ ∘ j) = z • (ψ ∘ j)) :
      T.val *ᵥ (ψ ∘ v) = z • (ψ ∘ v) := by
    apply Matrix.mulVec_injective_of_isUnit b.isUnit
    rw [back, mulVec_smul, mulVec_mulVec (M := b.val) (N := b⁻¹.val), Units.mul_inv, one_mulVec]
    simpa only [Units.val_mul, ← mulVec_mulVec] using h
  refine ⟨v,hv,?_,?_⟩
  · rw [fixed]
    have k : F.N₂ *ᵥ (ψ ∘ j) = 0 := by
      funext i
      rw [CurveAnchor.Legendre.Frame.N₂, ← (ψ).map_mulVec, ker, Pi.zero_apply, map_zero, Pi.zero_apply]
    have eq := conj ((Z.toArithmeticSystem.pull f).tr _ _ Q.a.inertia) 1 (by
      rw [show (b * (Z.toArithmeticSystem.pull f).tr _ _ Q.a.inertia * b⁻¹).val = 1 - F.N₂ from Q.loop, sub_mulVec, one_mulVec, k,
        sub_zero, one_smul])
    exact eq.trans (one_smul _ _)
  · intro p
    rw [up, smul_mulVec, conj _ (c p) (read p), inv_smul_smul₀ (hc p)]

/-- Project the given endpoint once, use its character on the common
chart, and descend to the original marking on the original ray. -/
theorem normalized (br : BettiBranches Z) (leg : IsLegendre Z) (spec : LegendreFamily.Spec R)
    (per : R.P = Z.P) (ar : R.toArithmeticSystem = Z.toArithmeticSystem)
    (Q : Endpoint C F x) (hC : e.base C.u = 1) (le : E ≤ D.E) :
    ∃ (Z' : Panel 2 (line E).H Ix) (R' : Coeff (line E).H Ix),
      BettiBranches Z' ∧ IsLegendre Z' ∧ LegendreFamily.Spec R' ∧ R'.P = Z'.P ∧
      R'.toArithmeticSystem = Z'.toArithmeticSystem ∧
      ∃ v : Ix → ℚ, v ≠ 0 ∧
        ((R'.pull f).tr _ _ Q.a.inertia).val *ᵥ (ψ ∘ v) = ψ ∘ v ∧
        ∀ p, ((R'.pull f).tr _ _ (Q.a.up Q.a p)).val *ᵥ (ψ ∘ v) = ψ ∘ v := by
  obtain ⟨M⟩ := CurveAnchor.Legendre.common E
  obtain ⟨m,j,hj,hI,hs⟩ := over_one (x := x) C hC le Q.a M
  obtain ⟨w,χ,hw,zero,read⟩ := kernel_character leg.integral (m.project Q)
  obtain ⟨Z',R',br',leg',spec',per',ar',_,_,_,_,_,_,action⟩ := twist br leg spec per ar j hj χ
  refine ⟨Z',R',br',leg',spec',per',ar',undo Q R' w hw zero
    (fun p => χ.scalar (m.g.send rfl rfl p)) (fun _ => χ.scalar_ne_zero _) ?_ ?_ ?_⟩
  · intro p
    rw [← m.tr Q Q p]
    exact read _
  · change (R'.tr _ _ (f.sendLift _ _ Q.a.inertia)).val = _
    rw [action, hI, χ.scalar_refl, inv_one, one_smul]
    rfl
  · intro p
    change (R'.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val = _
    rw [action]
    exact congrArg (fun t => (χ.scalar t)⁻¹ • (Z.tr _ _ (f.sendLift _ _ (Q.a.up Q.a p))).val) (hs p)

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart.Cubic
