import SectionConjecture.LogBound.TorusSamples.Test

/-!
# The common frames in the enlarged scalar jet space

Lemmas 12.2 and 17.1, §17.3. Read the integral matrix at the
actual complex embedding, including the graph equations and all
their bounded monomial multiples.
-/

namespace SectionConjecture.LogBound.TorusSamples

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

open MarkedCentres PriceRows Scales TorusCharts
attribute [local instance] Minors.field Minors.number Minors.finite

variable {τ : Type} {V : TorusCharts.Values l.T τ} {F : V.Presentation u}
  (L : RationalRows.ListBound H (F.slots ρ f.π.a)) (hv : V.Fits B)
  [Finite σ] [Finite ρ] [Finite τ] {P : Packet r E D B W t i q} {a : P.Label}

attribute [local instance] finite

variable (C : Centre P a H) (R : ℕ) (w : qbar →+* ℂ)

/-- Success of the additional scalar test. -/
def Passed : Prop :=
  MarkedPivots.Read (TorusCharts.entries hv C.g (r.level i)) (L.rows (r.level i) R)
    (w.comp C.ext.toQ) R (Packet.cutoff r i)

/-- The centre, matrix entries and minors are all read at
one and the same complex embedding. -/
theorem passed (h : ∀ j, |Real.log ‖w ((test L hv C R).ι ((test L hv C R).val j))‖| <
    Packet.cutoff r i) : Passed L hv C R w :=
  MarkedPivots.success _ _ _ _ h

/-- The measured inverse on the image and the algebraic rank
deficit at every required order use exactly these matrices. -/
def Frames (M : ℝ) : Prop :=
  let X := TorusCharts.entries hv C.g (r.level i)
  let Z := L.rows (r.level i) R
  ∀ d : Fin R,
    (∃ J : Pivot (matrix (d.val + 1) (algebraMap k k) X Z),
      Nat.card (Column (Slots σ ρ f.π.a ⊕ τ) (d.val + 1)) - J.index.1.val ≤
        (d.val + 1) ^ (2 * f.π.a - 1) ∧
      ∀ v : k →+* ℂ, J.index.1.val =
        Module.finrank ℂ (Jet.images (d.val + 1) v X Z)) ∧
    MarkedPivots.RightInverse (matrix (d.val + 1) (w.comp C.ext.toQ)
      ((w.comp C.ext.toQ) ∘ X) Z) M

/-- One threshold suffices over every centre, embedding and
admissible exponent pair at the fixed cutoff. -/
theorem frames (r : Stages f C₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {E : IntermediateField f.π.F ℂ_[p]} {B : Disk l.T ℂ_[p]}
      {W : Set (D.S → ℂ_[p])} {t q : ℕ} {P : Packet r E D B W t i q}
      {a : P.Label} (hv : V.Fits B) (C : Centre P a H) (w : qbar →+* ℂ),
        Passed L hv C R w → ∀ a s₀, r.window.admits a s₀ →
          Frames L hv C R w (Real.exp (ε * (r.round.k i : ℝ) ^ s₀)) := by
  have hk : Tendsto (fun i => (r.round.k i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp r.round.increasing.tendsto_atTop
  filter_upwards [hk.eventually (MarkedPivots.frames (k := k)
    (Slots σ ρ f.π.a ⊕ τ) (Rows H τ R) R r.window.toBand hε)] with i hi
  intro E B W t q P a hv C w hw d s₀ hs j
  have hg := marked_solution hv F C.g (r.level i)
  have h := RationalRows.pivot C.g (r.level i) _ hg.1 hg.2 L j.val R j.isLt
  exact ⟨h, hi d s₀ hs _ _ _ hw j h.choose⟩

end
end SectionConjecture.LogBound.TorusSamples
