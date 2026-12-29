import SectionConjecture.LogBound.PlaneAnchor.FaceContinuation
import SectionConjecture.LogBound.PlaneAnchor.BandMarking
import SectionConjecture.LogBound.PlaneAnchor.StripPoints

/-!
# Correcting plane markings along the coefficient face

Only the plane moves in this comparison. At the two ends of a short
strip its logarithm and the ray logarithms can differ by a term tending
to zero. Keep the entire positive turn over the strip to identify the
monodromy in the transported marking.
-/
set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent Coefficients FlagGeneration.CurveDetection
open CurveAnchor LinkFrame LegendreFamily
open scoped Topology unitInterval KaehlerDifferential Kronecker

open GradedPolarizationLaws
local notation "φ" => algebraMap ℚ ℂ
local notation "ψ" => algebraMap ℚ ℚ_[2]

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Finite ι] [Finite τ] {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {n c : Type} [Fintype n] [DecidableEq n] [Fintype c] [DecidableEq c]
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ}
    {V : Panel 2 P.star.U.H n} {X : Coeff P.star.U.H n}
    {A : S.H.Mark → Matrix n c ℚ} {D : P.ZeroSection}

namespace Ends

open Set

local notation "ρ" => GeneralLinearGroup.map (n := n) ψ

variable {s t : (polyChart S τ).H.Mark}
    {a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)}
    {b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t)}

/-- A single lifted path of punctured discs. `z` is a logarithm of the
*plane* coordinate. Its endpoint errors include the inverse multiplier.
The locations close after a turn but the markings need not close. -/
structure Sweep (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) where
  ε : I
  pos : 0 < ε
  m : (I × I) × I → P.star.U.H.Mark
  cont : ContinuousOn m ((univ ×ˢ Ioo 0 ε) ×ˢ univ)
  z : I × I → ℂ
  arg : ContinuousOn z (univ ×ˢ Ioo 0 ε)
  xy : I → P.Y.Pt
  time : ∀ i, xy i (P.p (MvPolynomial.X none)) = 0
  base : ∀ i, P.x.pt (xy i) = D.π.pt (p i)
  coord : ∀ v : (I × I) × I, v.1.2 ∈ Ioo 0 ε →
    Puiseux.q (z v.1 + (v.2 : ℝ)) =
      P.star.loc.pt (P.star.U.H.loc (m v)) (P.p (MvPolynomial.X none))
  closed : ∀ v : I × I, v.2 ∈ Ioo 0 ε → P.star.U.H.loc (m (v,0)) = P.star.U.H.loc (m (v,1))
  approach : ∀ i θ, Tendsto (fun v => P.star.loc.pt (P.star.U.H.loc (m v)))
    (𝓝[(univ ×ˢ Ioi 0) ×ˢ univ] ((i,(0 : I)),θ)) (𝓝 (xy i))
  left : Tendsto (fun r => z (0,r) - a.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  right : Tendsto (fun r => z (1,r) - b.ray.z r) (𝓝[>] (0 : I)) (𝓝 0)
  path : ∀ᶠ r in 𝓝[>] (0 : I), ∀ hr : 0 < r,
    Follows P.star.U.H (D.l.sendLift _ _ ((cut a r hr).up (cut b r hr) ((polyChart S τ).H.sail ⟦p⟧)))
      (fun i => m ((i,r),0))

/-- The plane and multiplier charts with the *given* projection and rays.
For `StripChart.of_points` use the principal open defining P. Evaluation
is unique by localization, including the inverse multiplier. Project
each ray with `FaceRay.of_multiplier_face` using the coefficients of P. -/
structure Charts (D : P.ZeroSection) where
  plane : PlaneAnchor.Transport.StripChart (D := (polyChart S τ).H) (U := D.M.star.U.H)
    (J := P.star.U.H)
    (D.M.edge P.chart.smooth_t D.h0) D.M.δ P.coords
    (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π)
  ray : ∀ (s : (polyChart S τ).H.Mark)
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)),
    PlaneAnchor.Transport.FaceRay (D := (polyChart S τ).H) (U := D.M.star.U.H)
      (D.M.edge P.chart.smooth_t D.h0) D.M.δ
      (D.M.i.ψ.comp P.p.toRingHom) (PlaneAnchor.Transport.stripEval D.π) a

/-- Supply the two fields of `Charts` from the localization of the
polynomial algebra and the free unit (see `Charts` and `StripFace`). -/
theorem charts (D : P.ZeroSection) : Nonempty (Charts D) := by
  sorry

/-- Use `StripChart.join` on the given two rays, lift the short band
and its turn by simple connectivity, and apply
`Band.Marking.follows` on the cuts. For the logarithm subtract the
principal log of the multiplier divided by the Tate period. -/
theorem sweep (D : P.ZeroSection) (chart : Charts D) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Nonempty (Sweep D a b q) := by
  sorry

/-- A rational change of the plane rows on one ray. -/
def Reads (D : P.ZeroSection) (X : Coeff P.star.U.H n) (N : Matrix n n ℚ)
    (U : S.H.Pt → Matrix n n ℂ) {s : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s)) (B : GL n ℚ) : Prop :=
  Tendsto (fun i => (1 - a.ray.z i • N.map φ) *
    (B.val.map φ * ((X.pull D.l).P (a.lift i)).val))
    (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt ((polyChart S τ).H.loc s))))

/-- Plane part of the path comparison. B may jump when the local
rational rows change. R is continuous in the marking on the strip. -/
def Move (D : P.ZeroSection) (X : Coeff P.star.U.H n) (U : S.H.Pt → Matrix n n ℂ)
    {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) (A B : GL n ℚ) : Prop :=
  ∃ (R : I → GL n ℂ) (G : I → GL n ℚ), Continuous (fun i => (R i).val) ∧
    (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
    ρ B * (X.pull D.l).tr _ _ (a.up b ((polyChart S τ).H.sail ⟦p⟧)) = ρ (G 1 * (G 0)⁻¹) * ρ A

variable (h : P.Boundary V N U) (hu : ∀ x, IsUnit (U x))
    (sound : Continuous V.P) (per : X.P = V.P)
    (arith : X.toArithmeticSystem = V.toArithmeticSystem)
    {p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)}

include h hu sound in
/-- Apply the marked strip expansion on connected windows through each
angle. As in `Boundary.strips`, undo the rational change in `expansion`,
retaining that change to convert the local regular value back to U.
`MarkedStrip.regular_along_path` gives continuity in the transported
marking. Restore each saved change in G before untwisting by N. -/
theorem regular (w : Sweep D a b p) :
    ∃ (R : I → GL n ℂ) (G : I → GL n ℚ),
      Continuous (fun i => (R i).val) ∧
      (∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i))) ∧
      ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
        ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
        (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i)))) := by
  sorry

include per arith in
/-- Apply `final_shift` at the two ends of the strip. The two shifts
compare the actual lifts with m. Compose them with G at the endpoints,
apply `tr_of_short` to the same cuts, and remove the two vanishing
logarithm errors using square zero. -/
theorem endpoints (sq : N * N = 0) (w : Sweep D a b p)
    (R : I → GL n ℂ) (G : I → GL n ℚ) (cont : Continuous (fun i => (R i).val))
    (eq : ∀ i, (G i).val.map φ * (R i).val = U (D.π.pt (p i)))
    (lim : ∀ i, Tendsto (fun r => (1 - w.z (i,r) • N.map φ) *
      ((G i).val.map φ * (V.P (w.m ((i,r),0))).val))
      (𝓝[>] (0 : I)) (𝓝 (U (D.π.pt (p i))))) :
    ∃ A B, Reads D X N U a A ∧ Reads D X N U b B ∧ Move D X U a b p A B := by
  sorry

/-- The two normalized matrices have the same invertible limit.
Their quotient tends to 1 and is a degree at most two polynomial in the
ray logarithm, whose norm tends to infinity. All positive-degree
coefficients vanish, and the constant term forces the same correction. -/
theorem unique (sq : N * N = 0) (hu : ∀ x, IsUnit (U x)) {A B : GL n ℚ}
    (ha : Reads D X N U a A) (hb : Reads D X N U a B) : A = B := by
  sorry

/-- Recover inertia by moving to the same ray with logarithm increased
by one. Its new correction is the positive turn times the old one.
Lift the constant path up to homotopy and use the continuity of the
strip reading to identify its two endpoint rows. -/
theorem inertia (sq : N * N = 0) (C : Continued S.H N U)
    (all : ∀ (s t : (polyChart S τ).H.Mark)
      (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
      (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
      (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t))
      (A B), Reads D X N U a A → Reads D X N U b B →
        ∃ q, p.Homotopic q ∧ Move D X U a b q A B)
    {A : GL n ℚ} (ha : Reads D X N U a A) :
    ρ A * (X.pull D.l).tr _ _ a.inertia = ρ (turnMatrix N sq)⁻¹ * ρ A := by
  sorry

omit [Current] [Fintype c] [DecidableEq c] in
include per in
/-- Push through the strict square. The projected ray has exactly the
original lift and logarithm, and the projected base point is unchanged
by the section equation. -/
theorem section_reads (v : SectionValues D V N U A) (s : S.H.Mark) :
    Reads D X N U (sectionRay D.square v.ray s) (v.change s) := by
  let T := fun x : (polyChart S τ).H.Pt =>
    MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) x.toRingHom
  have cast_reads {x y} (e : x = y) (a : T x) :
      (cast (congrArg T e) a).lift = a.lift ∧ (cast (congrArg T e) a).ray.z = a.ray.z := by
    subst y
    exact ⟨rfl, rfl⟩
  have facts := cast_reads (D.s.loc_lift s).symm
    (D.square.push (x := S.H.loc s) (v.ray s))
  have hz : (sectionRay D.square v.ray s).ray.z = (v.ray s).ray.z := facts.2
  have hl (i : I) : D.l.lift ((sectionRay D.square v.ray s).lift i) = (v.ray s).lift i := by
    have h : (sectionRay D.square v.ray s).lift = D.k.lift ∘ (v.ray s).lift := facts.1
    rw [h]
    exact congrArg (fun p : Pass P.star.U.H P.star.U.H => p.lift ((v.ray s).lift i)) D.marked
  unfold Reads
  rw [← D.π.loc_lift, Calibration.retract, hz]
  apply (v.reads s).congr'
  filter_upwards with i
  change _ = (1 - (v.ray s).ray.z i • N.map φ) *
    ((v.change s).val.map φ * (X.P (D.l.lift ((sectionRay D.square v.ray s).lift i))).val)
  rw [hl, per]

include h hu sound per arith in
theorem crossing (D : P.ZeroSection) {s t : (polyChart S τ).H.Mark}
    (a : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval s))
    (b : MarkedRay D.M.star.U.H (D.M.edge P.chart.smooth_t D.h0) ((polyChart S τ).H.eval t))
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ A B q, Reads D X N U a A ∧ Reads D X N U b B ∧ p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨q, hq, ⟨w⟩⟩ := sweep D (charts D).some a b p
  obtain ⟨R, G, hc, eq, lim⟩ := regular h hu sound w
  obtain ⟨A, B, ha, hb, mv⟩ := endpoints per arith h.square w R G hc eq lim
  exact ⟨A, B, q, ha, hb, hq, mv⟩

include h hu sound per arith in
theorem move {A B : GL n ℚ} (ha : Reads D X N U a A) (hb : Reads D X N U b B)
    (p : Path ((polyChart S τ).H.loc s) ((polyChart S τ).H.loc t)) :
    ∃ q, p.Homotopic q ∧ Move D X U a b q A B := by
  obtain ⟨A', B', q, hA, hB, hq, mv⟩ := crossing h hu sound per arith D a b p
  rw [unique h.square hu ha hA, unique h.square hu hb hB]
  exact ⟨q, hq, mv⟩

omit [Current] in
theorem restore {m : Type} [Fintype m] [DecidableEq m]
    {N : Matrix m m ℚ} (sq : N * N = 0) (z : ℂ) (W : Matrix m m ℂ) :
    W = (1 + z • N.map φ) * ((1 - z • N.map φ) * W) := by
  have h : N.map φ * N.map φ = 0 := by
    rw [← Matrix.map_mul, sq, Matrix.map_zero _ (map_zero _)]
  rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h, smul_zero, sub_zero,
    sub_add_cancel, Matrix.one_mul]

end Ends
end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
