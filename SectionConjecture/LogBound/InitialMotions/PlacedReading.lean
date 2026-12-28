import SectionConjecture.LogBound.InitialMotions.AdornedStep
import SectionConjecture.LogBound.TorusCovariance.PortCopies
import SectionConjecture.LogBound.ScalarSteps.MarkedStep

/-!
# Reading a marked scalar step after inserting the unchanged registers

The original arithmetic route is used for both pages. The comparison
between the two ports uses only the action of the route on active
letters and the original page zip.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.InitialMotions

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit CAT ShiftedLattice
open HodgeBounds RecoveryOrders ScalarSteps
open PadicSchanuel Polylogarithm FourierFrames TorusPaths FlagConstruction
open TorusActions TorusCovariance
open scoped Alphabet Kronecker

private theorem copied_eval {ι : Type} {W : Env ι} {U V Z : ThermalReg W.thermalScale}
    {D : ι → ℕ} [∀ j, NeZero (D j)] (e : ∀ j, U j × Z j ≃ V j)
    (g : JetRegister U D ⇝ JetRegister U D) (j : ι)
    {A : GL (Fin (D j) × U j) ℂ} (h : evalGL (X := JetRegister U D) j g = A) :
    let f := (Equiv.prodAssoc (Fin (D j)) (U j) (Z j)).trans ((Equiv.refl (Fin (D j))).prodCongr (e j))
    (evalGL (X := JetRegister V D) j
      (copiedGate (M := Leakage.mode W.thermalScale D) (X := U) (Z := Z) (Y := V)
        (MatrixIso.perm (X := U ◇ Z) (Y := V) e) g)).val =
      Matrix.reindex f f (A.val ⊗ₖ (1 : Matrix (Z j) (Z j) ℂ)) := by
  subst A
  exact copied_matrix (M := Leakage.mode W.thermalScale D) (X := U) (Z := Z) (Y := V)
    (q := MatrixIso.perm (X := U ◇ Z) (Y := V) e) g e rfl j

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r : RecoveryOrders G F S) {X : Type} [PeriodBounds.Alphabet X] {P : SeedTable}
  (d : SeedPreparation P X) (n : ℕ)
  {s : Shape} {N : ℕ} [NeZero N] (p : GL s.Wire (ZMod N) →* Equiv.Perm X)
  {D : F.ι → ℕ} [∀ i, NeZero (D i)]
  (g : JetRegister (F.page n X).post D ⇝ JetRegister (F.page n X).post D)

/-- Copy the original raw gate before selecting an index for a reading. -/
def placedGate : JetRegister (r.table n (X × d.W) d.pile).post D ⇝
    JetRegister (r.table n (X × d.W) d.pile).post D :=
  copiedGate (MatrixIso.perm (X := (F.page n X).post ◇ passive r d n)
    (Y := (r.table n (X × d.W) d.pile).post) (place r d n)) g

set_option maxHeartbeats 400000 in
/-- At a retained index keep both endpoint markings and the route
chosen for the active scalar letters. -/
theorem placed_read (v : AbsoluteValue ℂ ℝ) (c : s.Code)
    {i : s.Q} {y z : s.Q → ℂˣ} (L : Route N i y z) (a : Endpoint N y) (b : Endpoint N z)
    (j : F.ι)
    (read : evalGL j g = L.port (pageAction F n p j) v c (D j) a b) :
    evalGL j (placedGate r d n g) = L.port (placedAction r d n p j) v c (D j) a b := by
  apply Units.ext
  have h := Route.port_copies (pageAction F n p j) (placedAction r d n p j)
    (place r d n j) (place_action r d n p j) v c (D j) L a b
  exact (copied_eval (W := F.b.env F.side F.price) (U := (F.page n X).post) (Z := passive r d n)
    (V := (r.table n (X × d.W) d.pile).post) (place r d n) g j read).trans h.symm

local notation "env" => F.b.env F.side F.price

/-- The error and the two norm estimates of a raw step still hold
at the same tolerance after installing the passive registers. -/
theorem placed_fee (x y : Stable (Cell (env)) (F.page n X).post) {δ : ℝ}
    (fee : dist (run g (basePt (Leakage.mode (env).thermalScale D) ⊠ x))
      (basePt (Leakage.mode (env).thermalScale D) ⊠ y) ≤ δ ∧
      ArchDecay.Within (W := env) g δ) :
    dist (run (placedGate r d n g)
        (basePt (Leakage.mode (env).thermalScale D) ⊠ placedCell r d n x))
      (basePt (Leakage.mode (env).thermalScale D) ⊠ placedCell r d n y) ≤ δ ∧
    ArchDecay.Within (W := env) (placedGate r d n g) δ :=
  ⟨(step_dist r d n g x y).trans_le fee.1,
    copied_within (W := env) (M := Leakage.mode (env).thermalScale D)
      (X := (F.page n X).post) (Y := (r.table n (X × d.W) d.pile).post) (Z := passive r d n)
      (q := MatrixIso.perm (X := (F.page n X).post ◇ passive r d n)
        (Y := (r.table n (X × d.W) d.pile).post) (place r d n))
      g (place r d n) rfl fee.2⟩

end SectionConjecture.LogBound.InitialMotions
