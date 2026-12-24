import SectionConjecture.LogBound.OrdinarySamples.Cost
import SectionConjecture.LogBound.MarkedDraws.Minors

/-!
# Ordinary frames at every admissible exponent

A successful test gives the right inverses of §17.3 for the same algebraic centre.
-/

namespace SectionConjecture.LogBound.OrdinarySamples

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}
  {q : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open MarkedCentres MarkedAgreement PriceRows Scales
attribute [local instance] Minors.field Minors.number Minors.finite labels_finite
variable [Finite σ] [Finite ρ] {P : Packet r E D B W t i q} {a : P.Label}


variable (C : Centre P a H) (R : ℕ) (w : qbar →+* ℂ)

/-- Read the entire list, including the ordinary coordinates
themselves, at the embedding on the selected draw. -/
def Passed : Prop :=
  MarkedPivots.Read (MarkedJets.entries C.g (r.level i)) (H.list.rows (r.level i) R)
    (w.comp C.ext.toQ) R (Packet.cutoff r i)

/-- The successful ordinary test uses one embedding for both
the centre and all the minors at all retained orders. -/
theorem passed (h : ∀ j, |Real.log ‖w ((ordinary C R).ι ((ordinary C R).val j))‖| <
    Packet.cutoff r i) : Passed C R w :=
  MarkedPivots.success _ _ _ _ h

/-- The frame bound at every positive order in the catalogue,
with the rank and codimension recorded over one ground field. -/
def Frames (M : ℝ) : Prop :=
  ∀ d : Fin R,
    (∃ J : Pivot (matrix (d.val + 1) (algebraMap k k) (MarkedJets.entries C.g (r.level i))
      (H.list.rows (r.level i) R)),
      Nat.card (Column (Slots σ ρ f.π.a) (d.val + 1)) - J.index.1.val ≤
        (d.val + 1) ^ (2 * f.π.a - 1) ∧
      ∀ v : k →+* ℂ, J.index.1.val =
        Module.finrank ℂ (Jet.images (d.val + 1) v (MarkedJets.entries C.g (r.level i))
          (H.list.rows (r.level i) R))) ∧
    MarkedPivots.RightInverse (matrix (d.val + 1) (w.comp C.ext.toQ)
      ((w.comp C.ext.toQ) ∘ MarkedJets.entries C.g (r.level i)) (H.list.rows (r.level i) R)) M

/-- One threshold before choosing a packet, alternative, embedding
or admissible exponent pair. The lifting constant costs an arbitrarily
small fraction of the exponent in §17.3. -/
theorem frames (r : Stages f C₁) (H : D.ListOnOpen z α K e)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {W : Set (D.S → ℂ_[p])} {t q : ℕ} {P : Packet r E D B W t i q}
      {a : P.Label} (C : Centre P a H) (w : qbar →+* ℂ),
        Passed C R w → ∀ a s₀, r.window.admits a s₀ →
          Frames C R w (Real.exp (ε * (r.round.k i : ℝ) ^ s₀)) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hk.eventually (MarkedPivots.frames (k := k)
    (Slots σ ρ f.π.a) (Labels H R) R r.window.toBand hε)] with i hi
  intro E B W t q P a C w hw d s₀ hs j
  have h := MarkedJets.pivot C.g (r.level i) R j.val j.isLt
  exact ⟨h, hi d s₀ hs _ _ _ hw j h.choose⟩

end
end SectionConjecture.LogBound.OrdinarySamples
