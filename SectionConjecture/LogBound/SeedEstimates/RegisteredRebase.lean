import SectionConjecture.LogBound.SeedEstimates.OriginalOpen
import SectionConjecture.LogBound.SeedEstimates.DeskReference
import SectionConjecture.LogBound.SeedEstimates.StagedRegister
import SectionConjecture.LogBound.AbelianPanel.IntegralChoice

/-!
# A registered reference of the selected presentation

Use the integral marking of the given standard panel before pulling back
to the final desk. The evaluation and the registered legs are taken at
the supplied mark, including when several marks have the same image.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Period OrdinaryTree JointPlan.Centres WireSide PeriodFlags Function
open SeedCategory FlagRealization SAV AV Vertical TorusCharts
open AlgebraicGeometry GeometricFamilies AGp Cell AbelianPanel Module

attribute [local instance] Clarity.holds

universe z v v'

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {D₀ : Desk K}
    {src D : Subtype (principal D₀)} {N : Generators src} {B : Tests N}
    {s : LivePlan (admissible src B.selection) D} {ι : Type} [Finite ι]
    {π : MvPolynomial ι ℚ →+* D.1.A} {onto : Surjective π}
    {h d R : ℕ} {S : FlagData K h} {t : FrameData S d R}
    {data : SystemData} {j : Pass src.1 data.X.H}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {G₀ : SAV.AbVar k} {n₀ : ℕ} {V : Vertical.Family G₀ n₀} {O : OriginChart G₀}
    {T : V.B k} {τ : Type} {U : ScalarChart (V := V) T τ}
    {sec : V.Normalized O} {P : U.Pullback sec}
    {A : Type} [CommRing A] [Algebra (Localization.Away U.h) A]
    [Module.Finite (Localization.Away U.h) A] [Algebra.Etale (Localization.Away U.h) A]
    [Module.Free (Localization.Away P.d) (P.Cover A)]
    [Module.Finite (Localization.Away P.d) (P.Cover A)]
    [Algebra.Etale (Localization.Away P.d) (P.Cover A)]

variable {c : JetChart t D.1} {ι₀ : D.1.A →+* A} {x : D.1.A}
    {closed : ∀ i j l, S.δ i (S.dlog (S.δ j) l) = S.δ j (S.dlog (S.δ i) l)}

variable {H : Hall} {G : AGp (Sp H.E)} {E : G.VecExt}
    {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))} {n : ℕ}
    {L : C(H.Mark, E.total.Lie (AbelianPanel.base H))}
    {H₁ H₂ : Hall} {p : Pass H₁ H} {g : Pass H₂ H₁}
    {r : Pass D.1 H₂} {X : Panel 2 H₂ (Request h d)} {W : Panel 2 H₂ (Request h (R - 1))}
    {Q : Panel 2 H₂ (Unit ⊕ Fin h)}
    {units : Fin h → H₂.Aˣ} {logs : Fin h → C(H₂.Mark, ℂ)}
    {hz : ∀ i v, Complex.exp (logs i v) = H₂.eval v (units i)}


set_option maxHeartbeats 400000 in
/-- A regular mark with odd torsion supplies an extra reference of the
same live plan on the original arithmetic desk. -/
theorem LivePlan.GateAt.register_reference
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s
      ((tilt (jetSum (R := R) X W) R).pull r) c closed π onto ι₀ x)
    (plan : CentralPlan (admissible src B.selection) D
      ((tilt (jetSum (R := R) X W) R).pull r) (shiftedFlag S d R) s)
    (good : data.X.Good) (share : SharedReturns N data j) (hj : j.Principal) (iD : src ≤ D)
    {a : Basis (Fin h) ℚ ((single G.alg).HB (AbelianPanel.base H) ℚ 1)}
    (raw : Standard E Z a L) (hg : G.AbVar) (hu : E.Universal)
    (chosen : raw.Calibrated hg)
    (hL : ∀ y, E.total.exp (AbelianPanel.base H) (L y) = atMark E.total Z y)
    (rawPow : PolynomialPower ((raw.F.P.pull p).pull g) d X) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q)
    (o : D.1.Mark) (ho : D.1.eval o x ≠ 0) (hn : Odd n)
    (torsion : n • E.total.exp (AbelianPanel.base H) (L (p.lift (g.lift (r.lift o)))) = 0) :
    ∃ ref : PreparedTilt.Reference plan,
      PreparedTilt.RegisteredAt.{z,v,v'} (P := P) (B := B) (Z := data) ref.prepared ι₀ c closed
        π onto x o (j.comp (Desk.arrow (show src.1 ≤ D.1 from iD))) := by
  letI := ExpTheory.assembled
  letI := hg.toGood.connected (AbelianPanel.base H)
  obtain ⟨m, hm, rfl, lat, integral, hc⟩ := chosen
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, q, a, ready, _⟩ :=
    gate.reference_on_desk.{z,v,v'} good share hj iD raw hg hu hm hL lat integral hc
      rawPow torus boundary o ho hn torsion
  exact ⟨⟨_, q, a⟩, ready⟩

set_option maxHeartbeats 400000 in
/-- Adjoin the original mark to a single family of regular torsion marks
on the same cover. All issued windows will use this family. -/
theorem LivePlan.GateAt.register_all
    (gate : LivePlan.GateAt.{z,v} (P := P) (B := B) s
      ((tilt (jetSum (R := R) X W) R).pull r) c closed π onto ι₀ x)
    (plan : CentralPlan (admissible src B.selection) D
      ((tilt (jetSum (R := R) X W) R).pull r) (shiftedFlag S d R) s)
    (good : data.X.Good) (share : SharedReturns N data j) (hj : j.Principal) (iD : src ≤ D)
    {a : Basis (Fin h) ℚ ((single G.alg).HB (AbelianPanel.base H) ℚ 1)}
    (raw : Standard E Z a L) (hg : G.AbVar) (hu : E.Universal)
    (chosen : raw.Calibrated hg)
    (hL : ∀ y, E.total.exp (AbelianPanel.base H) (L y) = atMark E.total Z y)
    (rawPow : PolynomialPower ((raw.F.P.pull p).pull g) d X) (torus : PolynomialPower Q (R - 1) W)
    (boundary : CommonBoundary hz Q)
    (a₀ : PreparedTilt plan) (original : a₀.cols.OriginalAt c x)
    {J : Type} [Finite J] (o : Option J → D.1.Mark)
    (reg : ∀ i, D.1.eval (o i) x ≠ 0) (hn : Odd n)
    (torsion : ∀ i, n • E.total.exp (AbelianPanel.base H)
      (L (p.lift (g.lift (r.lift (o (some i)))))) = 0) :
    ∃ refs : J → PreparedTilt.Reference plan, ∀ i,
      PreparedTilt.RegisteredAt.{z,v,v'} (P := P) (B := B) (Z := data)
        (a₀.withOriginal refs i).prepared ι₀ c closed π onto x (o i)
        (j.comp (Desk.arrow (show src.1 ≤ D.1 from iD))) := by
  choose refs ready using fun i => gate.register_reference.{z,v,v'} plan good share hj iD
    raw hg hu chosen hL rawPow torus boundary (o (some i)) (reg _) hn (torsion i)
  refine ⟨refs, ?_⟩
  rintro (_ | i)
  · exact gate.issue.{z,v,v'} good share hj iD (o none) (reg none) a₀ original.1 original.2
  · exact ready i

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
