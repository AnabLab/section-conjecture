import SectionConjecture.LogBound.TorusSelection.PreparedCosts
import SectionConjecture.LogBound.CostedLists.PitchReserve

/-!
# Prices at the fixed source and scalar formats

Trchoice 34–107, 348–425. Retain the two simultaneous invoices
before any packet. The temperature floors may depend on both.
After choosing a book one can impose all the eventual requirements
of an open at the same stage as its growth and mesh bounds.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}
variable {q : WorkingAt z} {v : BudgetAt z}

open SeedEstimates PricePlan OperandLetters

open PriceChange TourFormats.ScalarBills CatalogueLevels.PhysicalLayer

variable {s : SourceTerms} {t : ScalarFormats} {r : Quoted z s v}
    {bills : TourFormats.ScalarBills r.reservation t}

open JointPlan.Centres MarkedDraws CostedLists

attribute [local instance] ListTerms.finite ListTerms.tails PacketRates.finite

/-- The regime of a working family, with one source and one scalar
format table. A choice of floors selects one family of books for the
whole sequence of packets. -/
structure PriceCert (v : BudgetAt z) (s : SourceTerms) (t : ScalarFormats) where
  quote : Quoted z s v
  bills : TourFormats.ScalarBills quote.reservation t
  books : ∀ T₀ : ℕ → ℝ, ∀ j, Booked bills (T₀ j)
  reference : ∀ T₀ j k₀ l, ReferenceBound (books T₀ j).E
    (CatalogueLevels.PhysicalLayer.jointReference u.shape u.band.width a.r.window.lambda₀
      z.t₀ quote.reservation.J k₀ (bills.input l).left (bills.input l).right)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Both reservations are made at the same cap and accuracy. -/
theorem price_cert (s : SourceTerms) (t : ScalarFormats) (z : LocalAt u) :
    ∃ v : BudgetAt z, Nonempty (PriceCert v s t) := by
  obtain ⟨v, r, p, h⟩ := quote_menus s t z
  choose books hb using h
  exact ⟨v, ⟨r, p, books, hb⟩⟩

omit [IsAlgClosed k] in
/-- The budget step of `Coverage.assemble` preserves the model witness.
Both families may depend on the particular model but precede the
choice of regime, and are unchanged in the price predicate. -/
theorem budget_of_formats (K : Certificates e)
    (M : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}, WorkingAt z → Type*)
    (source : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      (q : WorkingAt z), M q → SourceTerms)
    (scalar : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      (q : WorkingAt z), M q → ScalarFormats)
    (model : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      (q : WorkingAt z), K.model q → Nonempty (M q))
    (prices : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
      (q : WorkingAt z) (v : BudgetAt z) (m : M q),
      Nonempty (PriceCert v (source q m) (scalar q m)) → K.prices q v) :
    K.budgetTask := by
  intro a u z q hq
  obtain ⟨m⟩ := model q hq
  obtain ⟨v, cert⟩ := price_cert (source q m) (scalar q m) z
  exact ⟨v, prices q v m cert⟩

/-- Choices for preparing the packets. The dyadic exponent is common
to all the opens. The selector can read a packet and its alternative,
but has no argument for a lift, frame, window or replica. -/
structure PriceInputs (q : WorkingAt z) {v : BudgetAt z} {s : SourceTerms}
    {t : ScalarFormats} (cert : PriceCert v s t) where
  T₀ : ℕ → ℝ
  w : ∀ j, Charges q j
  rates : ℕ → PacketRates
  r₀ : ℕ
  bottom : ℕ+
  limits : WireLimits
  ε : ℝ
  bound : ℝ
  Emax : ℕ → ℝ → ℝ
  hε : 0 < ε
  R : ℕ → TraceRows.Region f.π.a
  C : ℝ
  c₀ : ℝ
  hC : 0 < C
  hc : 0 < c₀
  pick : ∀ j (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ), g.threshold ≤ i →
    Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q → Request (2 * f.π.a) a.d → g.Active → Choices s.formats t

variable {cert : PriceCert v s t}

/-- Fix the loss of precision for all presentations before reserving
any frame level, even for the empty family. -/
theorem precision_floor {ι : Type} [Finite ι] (m n : ι → ℕ) (b₀ : ℕ) :
    ∃ b : ℕ+, b₀ ≤ b.val ∧ ∀ t, (↑(m t * n t) : ℤ_[2]).valuation ≤ b.val := by
  let v (t : ι) := (↑(m t * n t) : ℤ_[2]).valuation
  obtain ⟨d, hd⟩ := (Set.finite_range v).bddAbove
  exact ⟨⟨max b₀ d + 1, Nat.succ_pos _⟩,
    (le_max_left b₀ d).trans (Nat.le_succ _),
    fun t => (hd ⟨t, rfl⟩).trans ((le_max_right _ _).trans (Nat.le_succ _))⟩

namespace PriceInputs

variable (d : PriceInputs q cert)

/-- One level for the complete product, chosen before the lift or
order of any observation. The bottom pays for the fixed loss of
precision of the restricted integral maps. -/
def top (i : ℕ) : ℕ :=
  d.bottom.val + ⌈(cert.quote.reservation.count : ℝ) * Real.log (a.r.round.k i)⌉₊

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Each factor is at least at the first level. -/
theorem top_pos (i : ℕ) : 1 ≤ d.top i :=
  d.bottom.pos.trans_le (Nat.le_add_right ..)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- The same level covers every fitted bin, including a fixed
loss from an adjusted lattice. Take zero loss for the original wire. -/
theorem top_length (i len loss : ℕ)
    (h : (len : ℝ) ≤ (cert.quote.reservation.count : ℝ) * Real.log (a.r.round.k i))
    (hl : loss ≤ d.bottom.val) : len + loss ≤ d.top i := by
  have hlen : len ≤ ⌈(cert.quote.reservation.count : ℝ) * Real.log (a.r.round.k i)⌉₊ := by
    exact_mod_cast h.trans (Nat.le_ceil _)
  rw [Nat.add_comm]
  exact Nat.add_le_add hl hlen

/-- Use the original invoice pair and floors throughout the sequence. -/
abbrev books (j : ℕ) := cert.books d.T₀ j

/-- The five designs to give to the horizontal frame product for
this packet, before selecting any sheet. -/
def five (j : ℕ) (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ)
    (hi : g.threshold ≤ i)
    (P : Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
      q.t i (q.w j).w.q) (ν : Request (2 * f.π.a) a.d) (y : g.Active) : Five :=
  (d.books j).templates (ν, d.pick j g i hi P ν y)

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- Put a stage condition, for example the simultaneous seed estimates,
in the threshold. All subsequent choices of spread and delay at this
packet retain the same charge and the same finite table. -/
theorem prepare (ok : ℕ → ℕ → Prop) (late : ∀ j, ∀ᶠ i in atTop, ok j i) :
    ∃ (env : ℕ → Envelope) (G₁ : ℕ → ℕ → ℝ)
      (b₀ : ∀ j, PreparedPlan a.r q.E z.B q.t (q.w j) v.regime),
      Tendsto (fun j => (b₀ j).plan.depth) atTop atTop ∧
      ∀ j, let w' := (d.w j).withEnvelope (env j)
           let T := w'.lists (d.books j)
           let n := Prescription.limit T.sizes
           let g := T.plan.base T.Λ v.regime (max j T.floor) n
           (d.w j).base.env.F ≤ (env j).F ∧
           (b₀ j).trace = MarkedCatalogue.TraceBounds.ofControl (d.R j) d.hC d.hc (d.Emax j (b₀ j).plan.env.F) ∧
           (∃ I C', (b₀ j).plan = (g.register T.Λ v.regime n).delayFor I C') ∧
           T.plan.Fits T.Λ v.regime (max j T.floor) n (b₀ j).plan ∧
           w'.OnPacket (d.books j) (G₁ j) (b₀ j) ∧
           ∃ A > (0 : ℝ), ∀ i, (b₀ j).plan.threshold ≤ i →
             let k : ℝ := a.r.round.k i
             ok j i ∧ (d.rates j).Paid k (G₁ j i) ∧ d.bound ≤ k ^ d.ε ∧
             (d.R j).Uniform a.r.window.toBand k d.C d.c₀ A ∧
             ∀ α σ, a.r.window.admits α σ → (d.R j).ContainsBoth (d.C * k) (d.c₀ * k ^ σ) :=
  prepare_charges_at_format d.books d.w d.rates (fun j env => env.pitch_reserve _ (d.rates j).one)
    cert d.r₀ d.limits d.ε d.bound d.Emax d.hε ok late d.R d.hC d.hc

end PriceInputs

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
