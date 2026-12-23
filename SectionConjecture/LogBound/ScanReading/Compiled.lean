import SectionConjecture.LogBound.ScanReading.Wires
import SectionConjecture.LogBound.WindowPrice.Price

/-!
# Every signed window of the compiled instructions

Lemmas 22.1–22.2 (`lem:compile5`, `lem:pivot`).
Hold one bank and one finite instruction fixed before passing to
the last gates, window, permutation and strike. Each negative price
then refers only to that instruction, the window and the strike.
-/

open Matrix

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit Schanuel.ShiftedLattice Filter
open Output (pair)
open WindowPrice (Gates gate gate_surj)
open scoped Kronecker Classical

variable {ι α : Type} {P : ℕ} [NeZero P] {u v : Term α} (p : Fin P)
  {m : ι → ℕ} [∀ i, NeZero (m i)]

variable {W : Env ι} {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- The two finite instructions share a single wire product.
Their upper bounds are taken before the last gates. -/
structure Compiled (W : Env ι) (R : ThermalReg W.thermalScale) (u v : Term α) where
  /-- Wire presentations and their sites at the successive scales. -/
  bank : ∀ i, Scored.Bank (R i)
  /-- The span of the sites is mild at the chosen scale. -/
  mild : W.Mild (fun i => Output.radius (bank i) / W.eps i)
  /-- Gates used on the leaves of the finite expressions. -/
  V : α → R ⇝ R
  /-- The two upper shifts. -/
  r : Bool → ℝ
  /-- The common product of wires at the original normalization. -/
  g : Cell W R
  /-- Its exact presentation at the normalization of the row problem. -/
  hg : g.plate (paired W _) = (program u v bank mild V r).wires.lat
  /-- Upper estimate for the first expression. -/
  left : u.read (fun a => (V a).enter g) ≤ shift g (r false)
  /-- Upper estimate for the second expression. -/
  right : v.read (fun a => (V a).enter g) ≤ shift g (r true)

/-- Passive last gates, in the form used by the price formula. -/
def lastGates (T : Bool → X ⇝ X) : Gates X.toReg := fun i b => unit (T b) i

namespace Compiled

variable (A : Compiled W (beltP P m ◇ X) u v) (T : Bool → X ⇝ X)

/-- The complete operand before selecting the present, with the last
gate acting by identity on the frequency factor. -/
def full (b : Bool) (z : Term α) : Cell W (beltP P m ◇ X) :=
  ((MatrixIso.ident (beltP P m)).par (T b)).enter (z.read fun a => (A.V a).enter A.g)

/-- The actual scored family. The disposable projection slots will be
overwritten by the two distinct cutoffs. -/
def family := program u v A.bank A.mild A.V A.r

/-- The full operand represents the restored term at the paired scale. -/
theorem represents (b : Bool) (z : Term α) :
    (A.full T b z).plate (paired W _) =
      WindowPrice.operand A.family (gates P m (lastGates T)) b z := by
  rw [full, image, evaluate A.hg]
  rfl

variable (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X))

/-- Supply every geometric condition in the complex signed reading. -/
def reading : WindowPrice.Reading u v P :=
  complex p A.family (lastGates T) Q (A.full T false u) (A.full T true v)
    (A.represents T false u) (A.represents T true v)
    (bounded A.hg A.left) (bounded A.hg A.right)

/-- The negative term sees neither of the last gates nor the transfer. -/
theorem internal (q : ℝ) :
    (A.reading p T Q).minus q = (WindowPrice.strike (atWindow p A.family) q).minus := rfl

open Topology

/-- The real price difference at any strike gives the gain of the
scanned expressions in the original volume units. -/
theorem signed (q : ℝ) :
    Tendsto (fun i : ι => Output.Family.weight u v P *
      ((A.reading p T Q).plus q i - (WindowPrice.strike (atWindow p A.family) q).minus i))
      W.U.toFilter (𝓝 (vol (scan p (A.full T false u) ⊔
        shift (Q.enter (scan p (A.full T true v))) (-q))
        - vol (scan p (A.full T false u)))) :=
  (A.reading p T Q).difference q

end Compiled

end
end SectionConjecture.LogBound.ScanReading
