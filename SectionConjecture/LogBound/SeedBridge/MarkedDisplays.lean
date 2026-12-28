import SectionConjecture.LogBound.SeedBridge.MarkedLevel
import SectionConjecture.LogBound.SeedEstimates.TiltedDisplays

/-!
# Common presentations on the marked level desk

Trperiod 1129–1157 and trmark 95–119. Keep the marked sector tests
and the transported jet on their original desk. A finite list of orders
then uses one refinement and one presentation of its coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary SeedCategory
open CategoryTheory Matrix MvPolynomial AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel

universe z₀ v₀ v₁

variable [Tangent.Current] {S J : Hall}
variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} (U : ScalarOpen V.family)
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]
    {H : Hall}
    {G : AGp (Sp H.E)} {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (AbelianPanel.base H))} {ι₀ : Sp k ⟶ Sp H.E}
    {F₀ : IntermediateField ℚ ℂ}

local notation "h₀" => n + AGp.dim (model Gav)

variable {N : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]

set_option maxHeartbeats 400000 in
/-- Take the tests before choosing any orders. In positive dimension
all the resulting displays can use one polynomial presentation, with
the cold requests still indexed by the original live occurrences. -/
theorem marked_sector_displays
    {a : Basis (Fin (n + (model Gav).dim)) ℚ ((single G.alg).HB (AbelianPanel.base H) ℚ 1)}
    (A : Standard E Z a L)
    (hL : ∀ v, E.total.exp (AbelianPanel.base H) (L v) = atMark E.total Z v)
    (D₀ : Desk F₀) (p₀ : Pass D₀ H) (bij : Function.Bijective p₀.ψ)
    (frac₀ : letI := D₀.val.toAlgebra; IsFractionRing D₀.A F₀)
    (cart : Cart ι₀ V.E.total E.total)
    (e : ι₀.pt (Sp.pt (algebraMap k ℂ)) = Sp.pt (algebraMap H.E ℂ))
    (hgen : atMark E.total Z (p₀.lift D₀.zero) =
      cart.pt e (V.E.total.map (algebraMap K ℂ)
        (by simp [IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K)))
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    {t : FlagData F₀ (n + (model Gav).dim)}
    {σ : F₀ →+* K}
    (orig : JetOver σ t (U.flagData hh hinj (cart.liftBasis A.b)))
    (hσ : ∀ w : F₀, algebraMap K ℂ (σ w) = w.val)
    {R₀ : Type} [CommRing R₀] (α : H.A ≃+* R₀)
    (φ : MvPolynomial (Fin h₀) ℚ →+* R₀) (hφ : φ.Etale)
    (y : Fin h₀ → H.Aˣ) (hy : ∀ j, α (y j) = φ (X j))
    (ht : ∀ j, t.y j = D₀.val (p₀.ψ (y j)))
    (p : Pass S H) (hp : p.ψ.Etale)
    (Y : Panel 2 S N) (C₀ : Panel 2 S c) (R : Panel 2 S r)
    (m : SpanMaps C₀ Y R (A.F.P.pull p))
    (sound : Y.Sound) (growth : Coefficients.Moderate Y.P)
    (w d : N → ℤ)
    (W : ∀ s j, (Y.fiber s).W j = std (-w) (-j))
    (Fil : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    {z : Fin h₀ → C(H.Mark, ℂ)}
    (hz : ∀ j s, Complex.exp (z j s) = H.eval s (y j))
    (hi : Complex.I ∈ H.E)
    (ak : ∀ j, CurveDetection.Anchor ((kummerPanel (hz j)).pull p))
    (f : Pass J S) (he : f.ψ.Etale) (hf : f.ψ.Finite)
    (fourA : Period.LevelFour ((A.F.P.pull p).pull f).toArithmeticSystem)
    (fourY : Period.LevelFour (Y.pull f).toArithmeticSystem)
    (u : (Panel.tate 2 J 0).Map (Y.pull f)) (hu : u.Mono)
    (ay : CurveDetection.Anchor (Y.pull f)) :
    ∃ (b : J.A) (x : J.Mark), b ≠ 0 ∧ Function.Injective (J.loc x).toRingHom ∧
      (∀ a, J.loc x (f.ψ (p.ψ a)) = (D₀.val (p₀.ψ a)).val) ∧
      ∃ (M : IntermediateField ℚ ℂ) (D : Desk M),
        (letI := D.val.toAlgebra; IsFractionRing D.A M) ∧
        ∃ g : Pass D J, g.Inlet b ∧ IsUnit (g.ψ b) ∧ g.lift D.zero = x ∧
          (∀ r, (D.val (g.ψ r) : ℂ) = J.loc x r) ∧
          let q := p.comp (f.comp g)
          (∀ w : M, IsAlgebraic K w.val) ∧
          ∃ (i : F₀ ≤ M) (T : FlagData M h₀),
          JetOver (IntermediateField.inclusion i).toRingHom t T ∧
          (∀ j, T.y j = D.val (q.ψ (y j))) ∧
          (∀ δ, ((A.F.P.pull p).pull (f.comp g)).matrix D.val δ =
            boundaryConnection (T.dlog δ)) ∧
          let v := fun j => (rescale (hz j)).comp (unitMap (hz j))
          ∃ (curve : DetectedBox (n := N) (Y.pull (f.comp g)) u.β (u.dR.map g.ψ))
            (logs : ∀ j, DetectedBox (n := FI.of (Fin 2)) ((fourPanel (hz j)).pull q)
              (v j).β ((v j).dR.map q.ψ)),
            (∃ (ω : Form curve.i (Unit ⊕ (Fin h₀))) (k : ℕ),
              let B := Box.mk (V := (A.F.P.pull p).pull (f.comp g)) (n := FI.of (Unit ⊕ (Fin h₀)))
                curve.box.coord AbelianPanel.relativeWeight (AbelianPanel.relativeGrade A.support)
                ω curve.box.c k
              B.X.Good ∧ DegreeEstimates.Native RealizableData B.X) ∧
            (∀ j, ∃ (w d : Fin 2 → ℤ) (ω : Form curve.i (Fin 2)) (k : ℕ),
              (logs j).system = companion curve.system (i := FI.of (Fin 2))
                ((fourPanel (hz j)).pull q) w d ω k) ∧
            let d₀ := (⟨D, principal.self D⟩ : Subtype (principal D))
            let family : Generators d₀ :=
              Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
            ∃ tests : Tests family, SharedReturns family curve.system (.id D) ∧
            (0 < h₀ →
              ∃ Q : Panel 2 D (Unit ⊕ Fin h₀),
                CommonBoundary (y := fun j => Units.map q.ψ.toMonoidHom (y j))
                  (z := fun j => (z j).comp q.lift) (fun j => log_on_pass (hz j) q) Q ∧
                ∀ {I : Type} [Finite I] (a' R' : I → ℕ),
                ∃ (P : ∀ j, Panel 2 D (Request h₀ (a' j)))
                  (V' : ∀ j, Panel 2 D (Request h₀ (R' j - 1)))
                  (frame : ∀ j, FrameData T (a' j) (R' j)),
                  (∀ j, PolynomialPower ((A.F.P.pull p).pull (f.comp g)) (a' j) (P j) ∧
                    PolynomialPower Q (R' j - 1) (V' j)) ∧
                  ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
                  ∃ (le : d₀ ≤ Ed) (m₀ : ℕ) (π : MvPolynomial (Fin m₀) ℚ →+* Ed.1.A)
                    (onto : Function.Surjective π), ∀ j,
                    ∃ (s : LivePlan (admissible d₀ tests.selection) Ed)
                      (b₀ : CentralPlan (admissible d₀ tests.selection) Ed
                        ((tilt (jetSum (R := R' j) (P j) (V' j)) (R' j)).pull
                          (Desk.arrow (show D ≤ Ed.1 from le))) (shiftedFlag T (a' j) (R' j)) s)
                      (c₀ : PreparedTilt b₀),
                      Nonempty (JetChart (frame j) Ed.1) ∧
                      (s.table π onto).Exhibits s.plan ∧
                      (c₀.cols.cold.live.table π onto).Exhibits c₀.cols.cold.live.plan ∧
                      requests.{z₀,v₀} (B := tests) c₀.cols.cold.live.plan c₀.cols.cold.live.allowed =
                        requests.{z₀,v₀} (B := tests) s.plan s.allowed ∧
                      ∀ ts : Set Ed.1.A, ts.Finite →
                        LivePlan.IdentityDisplay.{z₀,v₀,v₁} (B := tests) (Z := curve.system)
                          c₀.cols.cold.live π onto c₀.wt
                          ((Pass.id D).comp (Desk.arrow (show D ≤ Ed.1 from le))) ts) := by
  obtain ⟨b, x, hb, hx, same, M, D, field, g, inlet, unit, mark, read, alg,
      ⟨i, T, jet, coord, row⟩, curve, logs, native, comp, ⟨tests⟩, share⟩ :=
    marked_sector_tests U A hL D₀ p₀ bij frac₀ cart e hgen hh hinj orig hσ α φ hφ y hy ht
      p hp Y C₀ R m sound growth w d W Fil hz hi ak f he hf fourA fourY u hu ay
  refine ⟨b, x, hb, hx, same, M, D, field, g, inlet, unit, mark, read, alg,
    i, T, jet, coord, row, curve, logs, native, comp, tests, share, ?_⟩
  intro pos
  obtain ⟨Q, boundary, displays⟩ :=
    tilted_displays_on_pass.{z₀,v₀,v₁} (D := D) (n := N) (l := z) (y := y)
      (A.onPass p) m p f g fourA hz pos field T coord row curve logs tests share
  refine ⟨Q, boundary, ?_⟩
  intro I finite a' R'
  obtain ⟨P, V', powers, late⟩ := displays a' R'
  let frame := fun j => Classical.choice (exists_frameData T (a' j) (R' j))
  refine ⟨P, V', frame, powers, ?_⟩
  filter_upwards [late frame] with Ed plans
  have ht : Algebra.FiniteType ℚ Ed.1.A :=
    Algebra.FiniteType.trans (S := Ed.1.E) inferInstance inferInstance
  obtain ⟨m₀, π, onto⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  refine ⟨Ed.property.choose, m₀, π.toRingHom, onto, ?_⟩
  intro j
  obtain ⟨le, s, b₀, c₀, _, _, _, chart, _, _, req, _⟩ := plans j
  exact ⟨s, b₀, c₀, chart, s.exhibits π.toRingHom onto, c₀.cols.cold.live.exhibits π.toRingHom onto,
    req, fun ts fin => PreparedTilt.issued.{z₀,v₀,v₁} (B := tests) c₀ π.toRingHom onto
      curve.good share Hom.Principal.id le ts fin⟩

end SectionConjecture.LogBound.SeedBridge
