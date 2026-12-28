import SectionConjecture.LogBound.AbelianPanel.AfterLevel
import SectionConjecture.LogBound.SeedBridge.CommonTests

/-!
# Ordinary tests with the abelian boundary row at the chosen level

For #2719 and #2721. Restrict the abelian panel to the open used by
the Kummer anchors. Make the joint curve and Kummer tests at one
injective mark over the original scalar coordinates. Keep the companion
panels and both jet comparisons in the coordinates of those tests.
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
/-- A single level desk provides the two families of marked tests and
the exact boundary row in the ordered coordinates. The span and the
curve anchor are inputs on the indicated restrictions. -/
theorem marked_sector_tests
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
          (∃ (i : F₀ ≤ M) (T : FlagData M h₀),
            JetOver (IntermediateField.inclusion i).toRingHom t T ∧
            (∀ j, T.y j = D.val (q.ψ (y j))) ∧
            ∀ δ, ((A.F.P.pull p).pull (f.comp g)).matrix D.val δ = boundaryConnection (T.dlog δ)) ∧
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
            let family : Generators (⟨D, principal.self D⟩ : Subtype (principal D)) :=
              Listed D curve.system (.id D) (fun j => (logs j).system) (fun _ => .id D)
            Nonempty (Tests family) ∧ SharedReturns family curve.system (.id D) := by
  obtain ⟨b, hb, above⟩ := joint_sector_tests_of_relative (A.onPass p)
    Y C₀ R m sound growth w d W Fil hz hi p ak f he hf fourA fourY u hu ay
  obtain ⟨x, hx, same, compare⟩ := A.at_level_mark U hL D₀ p₀ bij frac₀ cart e hgen hh hinj
    orig hσ α φ hφ y hy ht (p.comp f) (RingHom.Etale.stableUnderComposition _ _ hp he)
  obtain ⟨M, D, field, g, inlet, unit, mark, read, tests⟩ := above x hx
  obtain ⟨alg, i, T, jets, coord, row⟩ := compare D field g inlet.principal read
  refine ⟨b, x, hb, hx, same, M, D, field, g, inlet, unit, mark, read, alg,
    ⟨i, T, jets, coord, ?_⟩, tests⟩
  rw [← Panel.pull_comp]
  exact row

end SectionConjecture.LogBound.SeedBridge
