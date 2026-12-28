import SectionConjecture.LogBound.JointPlan.Centres.ColdReset
import SectionConjecture.LogBound.JointPlan.Centres.GenericIssue
import SectionConjecture.LogBound.JointPlan.Centres.MarkedTargets
import SectionConjecture.LogBound.JointPlan.Centres.OriginalDisplay

/-!
# From a geometric ordinal to the two original products

Trmark 7–31 and 188–220. Use the same order as `Framed.spread_frames`.
The ordinal changes the marking on a given lift. Undoing the marking
recovers the original full product and both maps on the restriction,
without discarding any part of the fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.JointPlan.Centres.FullLift

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice MarkedWires NominatedFrames Restriction
open Active Active.Stage Realization MeasuredFlags ProbeProducts ActiveRegister
open TorusCharts.LevelMarkings
open scoped Alphabet Schanuel.Circuit

attribute [local instance] MarkedFibre.group Arena.Facts.holds StateSpace.CoreLaw.holds Frame.finite
  SpreadFrames.ring SpreadFrames.algebra
  MarkedWires.Family.first MarkedWires.Family.second

variable {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
    {vr : Grid.Rates} (G : GridInputs.Layer Q N vr) {h d : ℕ}

section

variable {Z : Systems} (a : Family Z.shape h d) (s p : ℕ) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (i : ℕ) (D : Display Z.shape) (B : LongBlocks Z)
    {R : Ingress Z (a.band (sch.scale i)) h d} {Ω : Type}
    (m : MarkedFibre R Ω) (ω : Ω)

/-- The marked representatives of a product are exact both on
the raw columns and on the two outputs. -/
structure Original (z : (Q.engine i).arena (wireAt a s sch.scale i).X) : Prop where
  central : R.central = a.view (sch.scale i)
  flags : B.Reads D
  inputs : ∀ x : R.allowed, ∃ y : (m.actual ω).allowed,
    (m.mark ω).raw m.base y.val = x.val ∧
    ((m.base.frame (m.mark ω)).act d).symm ((m.actual ω).poly y) = R.poly x ∧
    (TorusActions.copies m.S m.dup m.base.torus (m.mark ω).torus).symm
      ((m.actual ω).coeff y) = R.coeff x
  product :
    let t := targets a s Q p G.sheet u σ i D B (m.moving ω) (m.scalarChange ω)
    Arena.Caps ScaleCap.l ScaleCap.u z ∧
    Schanuel.Circuit.run t.e.toEquiv ((Q.engine i).arena.shift z (-ScaleCap.l)) =
      t.moving ⊠ t.scalar ∧
    Schanuel.Circuit.run (Schanuel.Circuit.invG t.e.toEquiv) (t.moving ⊠ t.scalar) =
      (Q.engine i).arena.shift z (-ScaleCap.l)

theorem original_of_split (hc : R.central = a.view (sch.scale i)) (hr : B.Reads D) :
    Original G a s p u σ i D B m ω (splitProduct a s Q p G.sheet u σ i D B) where
  central := hc
  flags := hr
  inputs := IntegralCut.reset_at _ m.coords R m.base (m.mark ω) m.dup (m.actual ω) (m.reads ω)
  product := reset_product a s Q p G.sheet u σ i D B m ω

end

variable {W I X O : FI} {R : ℕ} {b : CentralBand}
variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
    {P : LiftPairing (S := S) E K}
    (c a : WireSide W h d R b) (v : ℕ → K →+* ℂ)
    (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
    (T : ∀ i, P.Γ i → FullLift W I X O h d R)
    (D : ∀ i, P.Γ i → Reference h d → ℝ)

    (p : ℕ) (width ε : ℝ)
    {U : Type} [CommRing U] [IsDomain U] [Algebra U E]
    {A : Type} [Fintype A] {k : ℝ}
    (B : SpreadFrames U h d A) (delay : ℕ → ℕ) (hk : 1 < k) (i : ℕ)
    (ν : Request h d) (alt : A) (x : P.Γ i)

local notation "frm" => frame c a v energy w u σ C n T D
local notation "Z" => systems W h d R I X O
local notation "here" => b.band (sch.scale i)

/-- The actual common and arc tuples at one issued slot. The inputs
`mc` and `ma` are interpretations on the whole fibres and are fixed
before the choice of ordinal. The two products, their active and
dormant flags and their markers do not depend on this choice. -/
theorem at_ordinal
    (mc : MarkedFibre (c.basis.ingress here I X O (c.polynomial (sch.scale i)))
      (Frames (B.F ν alt) (((v i).comp x.toRingHom).comp (algebraMap U E))))
    (ma : MarkedFibre (a.basis.ingress here I X O (a.polynomial (sch.scale i)))
      (Frames (B.F ν alt) (((v i).comp (P.pair i x).toRingHom).comp (algebraMap U E))))
    (j : Fin (B.count P delay hk i ν alt)) :
    let l := pullback (B.F ν alt) ((v i).comp x.toRingHom)
      (B.send P delay hk i ν alt x.toRingHom (v i) j)
    let r := pullback (B.F ν alt) ((v i).comp (P.pair i x).toRingHom)
      (B.send P delay hk i ν alt (P.pair i x).toRingHom (v i) j)
    let s := ((Z).shape.format width).levels ε
    Original G (frm).common s p u σ i ((frm).mainFlags i x) (left energy T i x) mc l
      ((frm).splitCommon G p u σ width ε (left energy T) i x) ∧
    Original G (frm).arc s p u σ i ((frm).arcFlags i x) (right energy T i x) ma r
      ((frm).splitArc G p u σ width ε (right energy T) i x) := by
  intro l r s
  have hr := reads c a v energy w u σ C n T D i x
  exact ⟨original_of_split G (frm).common s p u σ i _ _ mc l rfl hr.1,
    original_of_split G (frm).arc s p u σ i _ _ ma r rfl hr.2⟩

end SectionConjecture.LogBound.JointPlan.Centres.FullLift

namespace SectionConjecture.LogBound.TorusLevels

open SAV OAI.NumberTheory.Transcendence PeriodBounds Groups PeriodBounds.ExactCosts
open Construction MarkedWires MeasuredFlags
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry MarkedDraws MarkedCentres Scales TorusCharts
open MarkedSelection JointPlan JointPlan.Centres JointPlan.Centres.LiftPairing LevelMarkings
open OAI.AlgebraicGeometry.ZilberPink.Nonstandard Grid

attribute [local instance] Counterexample.Coordinates.completedAlgebra
  Packet.ground Packet.tower fibreFintype fibreNonempty
  SpreadFrames.ring SpreadFrames.algebra Frame.finite Arena.Facts.holds StateSpace.CoreLaw.holds
  MarkedWires.Family.first MarkedWires.Family.second

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {t i d : ℕ} {Y : Roof qbar Set.univ}
  [NumberField f.π.F] [Algebra f.π.F ℂ]

namespace PreparedPlan.Framed

variable {U : Opens D} {w₁ : Working U} {z₀ : Regime}
  {a : PreparedPlan r E B t w₁ z₀} {hi : a.plan.threshold ≤ i}
  {P : Packet r E D B U.W t i w₁.w.q}
  {U₁ S₁ E₁ K₁ : Type} [CommRing U₁] [IsDomain U₁]
  [CommRing S₁] [CommRing E₁] [Algebra S₁ E₁] [Nontrivial E₁] [Algebra U₁ E₁]
  [Module.Free S₁ E₁] [Module.Finite S₁ E₁] [Algebra.Etale S₁ E₁]
  [Field K₁] [IsAlgClosed K₁] [CharZero K₁] [Algebra.IsAlgebraic ℚ K₁]
  (p₁ : LiftPairing (S := S₁) E₁ K₁) (r₁ : ℕ)
  (e : a.Framed (FractionRing U₁) ⟨Module.finrank S₁ E₁, degree_pos (p₁.common r₁)⟩ i hi P d Y)
  (b₁ : SpreadFrames U₁ (2 * f.π.a) d a.plan.Active) (hb : e.frame = b₁.generic)
  (ν : Request (2 * f.π.a) d) (alt : a.plan.Active)

variable {W I X O : FI} {R : ℕ} {b₀ : CentralBand}
  {V : Flags.Survey} {sch : V.Schedule} {Q : GridInputs.Input sch} {N : ℕ}
  {vr : Grid.Rates} (G₁ : GridInputs.Layer Q N vr)
  (c₀ a₀ : WireSide W (2 * f.π.a) d R b₀) (v : ℕ → K₁ →+* ℂ)
  (energy : ℝ) (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)
  (T : ∀ i, p₁.Γ i → FullLift W I X O (2 * f.π.a) d R)
  (D₀ : ∀ i, p₁.Γ i → Reference (2 * f.π.a) d → ℝ)
  (p₀ : ℕ) (width ε : ℝ)

local notation "frm" => FullLift.frame c₀ a₀ v energy w u σ C n T D₀
local notation "Z" => Restriction.systems W (2 * f.π.a) d R I X O

omit [CharZero k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- At exactly the address used by `spread_frames`, both marked products
are the original ones after resetting, including on discarded lifts. -/
theorem original_slot {q : ℕ+}
    (hn : (q : ℕ) = (e.issue.terms.marks 0 ν alt : ℕ) / Fintype.card (p₁.Γ r₁))
    (mc : ∀ x : p₁.Γ r₁, MarkedFibre
      (c₀.basis.ingress (b₀.band (sch.scale r₁)) I X O (c₀.polynomial (sch.scale r₁)))
      (Frames (b₁.F ν alt) (((v r₁).comp x.toRingHom).comp (algebraMap U₁ E₁))))
    (ma : ∀ x : p₁.Γ r₁, MarkedFibre
      (a₀.basis.ingress (b₀.band (sch.scale r₁)) I X O (a₀.polynomial (sch.scale r₁)))
      (Frames (b₁.F ν alt)
        (((v r₁).comp (p₁.pair r₁ x).toRingHom).comp (algebraMap U₁ E₁))))
    (slot : p₁.Γ r₁ × Fin q) :
    let x := slot.1.toRingHom
    let y := (p₁.pair r₁ slot.1).toRingHom
    let j := finCongr (congrArg Subtype.val (spread_count p₁ r₁ e b₁ hb ν alt hn)) slot.2
    let l := pullback (b₁.F ν alt) ((v r₁).comp x)
      (b₁.send p₁ e.delay e.scale r₁ ν alt x (v r₁) j)
    let r := pullback (b₁.F ν alt) ((v r₁).comp y)
      (b₁.send p₁ e.delay e.scale r₁ ν alt y (v r₁) j)
    let s := ((Z).shape.format width).levels ε
    FullLift.Original G₁ (frm).common s p₀ u σ r₁ ((frm).mainFlags r₁ slot.1)
      (FullLift.left energy T r₁ slot.1) (mc slot.1) l
      ((frm).splitCommon G₁ p₀ u σ width ε (FullLift.left energy T) r₁ slot.1) ∧
    FullLift.Original G₁ (frm).arc s p₀ u σ r₁ ((frm).arcFlags r₁ slot.1)
      (FullLift.right energy T r₁ slot.1) (ma slot.1) r
      ((frm).splitArc G₁ p₀ u σ width ε (FullLift.right energy T) r₁ slot.1) :=
  FullLift.at_ordinal G₁ c₀ a₀ v energy w u σ C n T D₀ p₀ width ε b₁ e.delay e.scale
    r₁ ν alt slot.1 (mc slot.1) (ma slot.1)
      (finCongr (congrArg Subtype.val (spread_count p₁ r₁ e b₁ hb ν alt hn)) slot.2)

end PreparedPlan.Framed
end SectionConjecture.LogBound.TorusLevels
