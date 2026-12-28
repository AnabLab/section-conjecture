import SectionConjecture.LogBound.MarkedCharts.NamedRoute
import SectionConjecture.LogBound.MarkedCharts.HallChosenFrames

/-!
# From the continued sections to the two moving copies

Use the full frame of each issued name, before reading the smaller
wire. The ordering is on occurrences, so a repeated name uses exactly
the same entry of the given tuple.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Transport
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings LevelTorsors
open PadicSchanuel MarkedWires JointPlan.ProbeProducts
open Nonstandard Grid ValuedLattice DigitWindows Groups JointPlan.Centres
open scoped Alphabet

local instance : Digit := ⟨2, Nat.prime_two⟩
attribute [local instance] MarkedFibre.group

variable {H : Hall} {N : Type} {ι : N → Type} [∀ n, Fintype (ι n)]
    [∀ n, DecidableEq (ι n)] {b : ℕ}
    {X : ∀ n, ArithmeticSystem 2 H (ι n)} {h : ∀ n, (X n).Integral}
    {F : ∀ n, ∀ l : ℕ, Torsor H.A (GL (ι n) (ZMod (2 ^ l)))}
    (full : ∀ n l, IsFrameTorsor (h n).onAnchorZ l (F n l))
    {Z : Systems} {I : Type} (u : I → H.Aˣ)
    {D : Type} (name : D → N) (order : Z.moving.α ≃ Σ d, ι (name d))
    {t : H.Mark}
    (p : EtalePathAction.Line (H.loc H.zero).toRingHom (H.loc t).toRingHom)
    (a : Frames (family (fun n => F n (b + 1)) u) (H.loc t).toRingHom)

/-- Moving columns on the geometric tuple, before adjoining the time
and ramp letters to its scalar part. -/
def movingAt {G : ∀ n, Torsor H.A (GL (ι n) (ZMod (2 ^ (b + 1))))}
    (tag : ∀ n, IsFrameTorsor (h n).onAnchorZ (b + 1) (G n))
    (u : I → H.Aˣ) {D : Type} (name : D → N) (order : Z.moving.α ≃ Σ d, ι (name d))
    {y : H.A →+* ℂ} (p : EtalePathAction.Line (H.loc H.zero).toRingHom y)
    (a : Frames (family G u) y)
    {K : Region} (hl : K.len ≤ b + 1) : AddAut (Columns Z.moving.α K) :=
  let e := (LinearEquiv.piCongrLeft (Word K) (fun _ => Word K) order).toAddEquiv
  e.trans (((atAnchor tag u).dual.columns p a hl name).trans e.symm)

/-- Apply the full transport equation of each section at the same
marked tuple. Only the ordered matrix over the fraction field needs to
be identified with the moving transport. -/
theorem sections_reset [DecidableEq D] {K : Region} (hl : K.len ≤ b + 1)
    (Y : Smooth Z.moving.α) (hy : Y.Regular) (T : ∀ n, GL (ι n) ℤ_[2])
    (carried : ∀ n, let tower := HallFrames.chosen (full n)
      (tower.T (b + 1)).pushSol (ArithmeticSystem.toDigitRing (b + 1) (T n))
        (a (.inl n)) = tower.frame (b + 1) t)
    (blocks : Y.m.val = (blockDiagonal' (fun d =>
      (T (name d)).val.map (algebraMap ℤ_[2] ℚ_[2]))).submatrix order order)
    [Fintype I] [DecidableEq I] {k d : ℕ} {ingress : Ingress Z K k d}
    {Ω : Type} (m : MarkedFibre ingress Ω) (v : Ω) :
    let tag := fun n => full n (b + 1)
    let read := fun g => movingAt (Z := Z) tag u name order p g hl
    let f := here tag u a
    m.base.moving = read f → (m.mark v).moving = read a →
      (primalFrame K (read f))⁻¹ * primalFrame K (read a) = reduceP K Y.moveZ ∧
      m.moving v = renameP K Y.moveZ⁻¹ ∧
      ∀ ω, m.reset ω Y = MarkedFibre.both ((m.mark v).raw (m.mark ω)) := by
  intro tag read f href hv
  -- The ordered comparison uses only the original geometric units.
  let S : Polylogarithm.Shape :=
    { m.S with Q := I, Y := I, sel := id, finQ := inferInstance, finY := inferInstance,
               decQ := inferInstance, decY := inferInstance }
  let B := orderedSources (S := S) (Z := Z) tag u name order p
  let : DecidableEq (orderedSources (S := S) (Z := Z) tag u name order p).positions :=
    inferInstanceAs (DecidableEq D)
  have eq : (primalFrame K (read f))⁻¹ * primalFrame K (read a) = reduceP K Y.moveZ :=
    B.starting hl f a Y T carried hy blocks
  refine ⟨eq, ?_⟩
  rw [← href, ← hv] at eq
  exact ⟨m.moving_of_level v Y eq, fun ω => m.reset_of_level ω Y v eq⟩

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
