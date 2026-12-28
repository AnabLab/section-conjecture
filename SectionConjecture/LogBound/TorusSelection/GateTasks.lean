import SectionConjecture.LogBound.TorusLevels.JointExperiment
import SectionConjecture.LogBound.TorusLevels.ReceiverMatching
import SectionConjecture.LogBound.TorusLevels.FramedPackets
import SectionConjecture.LogBound.TorusSelection.GateShape
import SectionConjecture.LogBound.TorusSelection.Inputs

/-!
# Seven inputs to the marked gate lists

Sections 12–14 and 17–23.8, trmark 193–220 and 437–483, trchoice 348–405,
trmean 190–268, trperiod 1176–1183, trsync 100–164, addendum Statement 9
and Proposition 15 with errata A-1 and A-3 through A-6.

The conclusion of `assemble` unfolds to the statement of `gate_lists`.
The construction is conditional on seven producers. The experiment receives
the earlier certificates, the identification with the framed issue
and the realizing receiver lists with their own certificate.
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

/-- One stage in the original, fixed setup. -/
structure StageAt (e : Setup l) where
  r : Stages f e.exponent
  ha : r.Affine
  d : ℕ
  R₀ : ℕ
  hd : 0 < d
  hR : d < R₀

/-- The chart and the register cannot depend on time or tolerance. -/
structure RegisterAt (a : StageAt e) where
  V : TorusCharts.Values l.T (Fin (2 * f.π.a))
  F : V.Presentation (fun y : e.Y => y.val)
  W : FI
  band : MarkedWires.CentralBand

variable {a : StageAt e} {u : RegisterAt a}

/-- The register fixes the actual gate systems before any tolerance is given. -/
abbrev RegisterAt.shape (u : RegisterAt a) := (e.gateSystems u.W a.d a.R₀).shape

/-- All local inputs, including the original multiple and level data. -/
structure LocalAt (u : RegisterAt a) where
  t₀ : ℕ
  ht : 1 ≤ t₀
  δ : ℝ
  hδ : 0 < δ
  hδ₁ : δ ≤ 1
  B : Disk l.T ℂ_[p]
  hv : u.V.Fits B
  W : Patch e.T (PadicAlgCl p)
  hw : Nested W B
  J : Finset (PadicAlgCl p)
  hj : FiniteDimensional ℚ_[p] (field ℚ_[p] J)
  s : l.Multiple
  data : LocalData W (fun z : e.Y => z.val) J s
  levels : ∀ n j, TorusCharts.input hv hw data n j ∈ field ℚ_[p] J

/-- Prefix chooses a presentation and a width on the specified register. -/
def Prefix (good : ∀ a : StageAt e, RegisterAt a → Prop) : Prop :=
  ∀ a, ∃ u, good a u

/-- Local chooses the disk conditions first. The multiple and neighbourhood
come only after J. Pass all valid instances to the next step. -/
def Local (u : RegisterAt a) (good : LocalAt u → Prop) : Prop :=
  ∀ t₀ : ℕ, ∀ ht : 1 ≤ t₀, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ hδ₁ : δ ≤ 1,
    ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧
      ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : u.V.Fits B,
      ∀ W : Patch e.T (PadicAlgCl p), ∀ hw : Nested W B,
      ∀ᶠ J : Finset (PadicAlgCl p) in atTop, ∀ hj : FiniteDimensional ℚ_[p] (field ℚ_[p] J),
        ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
          ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
          ∀ data : LocalData W (fun z : e.Y => z.val) J s,
          ∀ h : ∀ n j, TorusCharts.input hv hw data n j ∈ field ℚ_[p] J,
            good ⟨t₀, ht, δ, hδ, hδ₁, B, hv, W, hw, J, hj, s, data, h⟩

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {z : LocalAt u}

/-- The same model, plan and rational list, down to the actual shrinking family. -/
structure WorkingAt (z : LocalAt u) where
  Xp : MarkedAgreement.Plan z.s c e.A
  D : z.s.Ring c
  E : IntermediateField f.π.F ℂ_[p]
  t : ℕ
  finite : FiniteDimensional f.π.F E
  ready : RowAssembly.Ready a.r E z.B t D
  included : Xp.Included E
  Hl : D.ListOnOpen (fun y : e.Y => y.val) e.A.rate e.A.field e.A.exponent
  L : RationalRows.ListBound Hl (u.F.slots e.Y f.π.a)
  contains : Contains E L.ground.field
  U₀ : ℕ → MarkedSelection.Opens D
  w : ∀ j, Working (OrdinaryLevels.refineOpens Xp Hl (U₀ j))
  shrinks : ∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S

/-- Opens puts the extension after the marked plan and the initial
opens after the rational list, before the working family. -/
def Opens (z : LocalAt u) (good : WorkingAt z → Prop) : Prop :=
  ∀ Xp : MarkedAgreement.Plan z.s c e.A,
    ∃ E₁ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₁ ∧
    ∀ (D : z.s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
      ∀ hE : FiniteDimensional f.π.F E, E₁ ≤ E → ∀ hr : RowAssembly.Ready a.r E z.B t D,
      ∀ hi : Xp.Included E,
      ∀ (Hl : D.ListOnOpen (fun y : e.Y => y.val) e.A.rate e.A.field e.A.exponent)
        (L : RationalRows.ListBound Hl (u.F.slots e.Y f.π.a)), ∀ hc : Contains E L.ground.field,
      ∃ U₀ : ℕ → MarkedSelection.Opens D,
        let O := fun j => OrdinaryLevels.refineOpens Xp Hl (U₀ j)
        ∀ w : ∀ j, Working (O j),
        ∀ hs : (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S),
          good ⟨Xp, D, E, t, hE, hr, hi, Hl, L, hc, U₀, w, hs⟩

/-- The source cap covers the discarded lifts as well. -/
structure BudgetAt (z : LocalAt u) where
  Bc : ℝ
  D₀ : ℝ
  C : ℝ
  cap : JointPlan.Frame.sourceCap u.shape u.band.width a.r.window.lambda₀ z.t₀ ≤ Bc
  hl : 0 < D₀
  hc : 0 < C

/-- The chosen budget uses the original stage and tolerance. -/
def BudgetAt.regime (v : BudgetAt z) :=
  PhysicalPrograms.regime a.r.window.toBand (2 * f.π.a) a.d z.hδ
    (JointPlan.Frame.sourceCap_nonneg.trans v.cap) v.hl v.hc

variable {q : WorkingAt z} {v : BudgetAt z}

/-- Packet data over the common regime. The shape, field and depth
choices are made once before the first selected schedule. -/
abbrev SequenceAt (q : WorkingAt z) (v : BudgetAt z) :=
  GateSequence a.r q.E z.B q.t a.d e.g.roof q.Hl q.w v.regime

/-- The same framed family supplies the ordinary, main H and internal blocks.
Both H estimates and their trace slices refer to this single pair. -/
def Packets (q : WorkingAt z) (v : BudgetAt z) (good : SequenceAt q v → Prop) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (lifts : ℕ+)
    (fr : GateSequence.Framed a.r q.E z.B q.t a.d e.g.roof q.Hl q.w v.regime A lifts),
    good fr.issue

/-- The physical matching is on the issued lists at the given place. -/
abbrev Rule (b : SequenceAt q v) :=
  b.PhysicalMatching q.L z.hv e.g.place e.pair le_rfl

/-- Compare both readings in the experiment on these same registers. -/
def Trials (b : SequenceAt q v) (φ : Rule b) : Prop :=
  (b.priced q.L z.hv e.g.place e.pair le_rfl (b.toMatching φ)).SameExperiment
    (b.registers φ) u.shape u.band.width a.R₀ z.t₀ z.δ v.Bc a.ha

/-- These predicates describe the geometric facts that travel with a choice.
Use one fixed family for the entire proof. No field of this structure
supplies an existence proof. -/
structure Certificates (e : Setup l) where
  chart : ∀ a : StageAt e, RegisterAt a → Prop
  site : ∀ {a : StageAt e} {u : RegisterAt a}, LocalAt u → Prop
  model : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}, WorkingAt z → Prop
  prices : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u},
    WorkingAt z → BudgetAt z → Prop
  blocks : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    {q : WorkingAt z} {v : BudgetAt z}, SequenceAt q v → Prop
  accepted : ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    {q : WorkingAt z} {v : BudgetAt z} (b : SequenceAt q v), Rule b →
      b.ReceiverLists q.L z.hv e.g.place e.pair le_rfl → Prop

namespace Certificates

variable (K : Certificates e)

/-- Choose disk restrictions and a multiple cutoff on the fixed chart. -/
def localTask : Prop :=
  ∀ (a : StageAt e) (u : RegisterAt a), K.chart a u → Local u K.site

/-- Keep a model certificate on every permitted shrinking family. -/
def opensTask : Prop :=
  ∀ {a : StageAt e} {u : RegisterAt a} (z : LocalAt u), K.site z → Opens z K.model

/-- Reserve prices before issuing packets or selecting a schedule. -/
def budgetTask : Prop :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} (q : WorkingAt z),
    K.model q → ∃ v, K.prices q v

/-- Build a growing family of framed packets at those prices. -/
def packetsTask : Prop :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u}
    (q : WorkingAt z) (v : BudgetAt z), K.prices q v → Packets q v K.blocks

/-- Every earlier certificate and the framing that produced this sequence. -/
structure Issued (b : SequenceAt q v) : Prop where
  chart : K.chart a u
  site : K.site z
  model : K.model q
  prices : K.prices q v
  blocks : K.blocks b
  frame : ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (lifts : ℕ+)
    (fr : GateSequence.Framed a.r q.E z.B q.t a.d e.g.roof q.Hl q.w v.regime A lifts),
    b = fr.issue

/-- The very lists realizing the rule must carry its geometric certificate. -/
def realized (b : SequenceAt q v) (φ : Rule b) : Prop :=
  ∃ R : b.ReceiverLists q.L z.hv e.g.place e.pair le_rfl,
    (∀ n i hi ht P C,
      let _ := e.g.place.valuation
      (R n i hi ht P C).Realizes (φ n i hi ht P C)) ∧ K.accepted b φ R

/-- Pass the framing and the realized rule together into the experiment. -/
def receiver (b : SequenceAt q v) (φ : Rule b) : Prop :=
  K.Issued b ∧ K.realized b φ

/-- Realize the physical rule by lists on the same marked fibres. -/
def matchTask : Prop :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (b : SequenceAt q v), K.Issued b → ∃ φ : Rule b, K.realized b φ

/-- Install all later tests on the original priced experiment. -/
def experimentTask : Prop :=
  ∀ {a : StageAt e} {u : RegisterAt a} {z : LocalAt u} {q : WorkingAt z}
    {v : BudgetAt z} (b : SequenceAt q v) (φ : Rule b), K.receiver b φ → Trials b φ

end Certificates

/-- Literal target of gate_lists. The source file containing the open proof
is deliberately absent from the imports. -/
def Target (l : o.Charts f.π.toProjector) : Prop :=
    ∃ e : Setup l, ∀ r : Stages f e.exponent, ∀ ha : r.Affine, ∀ d R₀ : ℕ, 0 < d → d < R₀ →
      ∃ (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (F : V.Presentation (fun a : e.Y => a.val))
        (shape : MarkedWires.Shape) (width : ℝ),
      ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, ∀ hδ : 0 < δ, δ ≤ 1 →
      letI := e.g.number
      letI := e.g.arch
      ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧
        ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : V.Fits B,
        ∀ W : Patch e.T (PadicAlgCl p), ∀ hw : Nested W B,
        ∀ᶠ J : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] J) →
          ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
            ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
            ∀ b₀ : LocalData W (fun z : e.Y => z.val) J s,
              (∀ n j, TorusCharts.input hv hw b₀ n j ∈ field ℚ_[p] J) →
            ∀ Xp : MarkedAgreement.Plan s c e.A,
              ∃ E₁ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₁ ∧
              ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
                FiniteDimensional f.π.F E → E₁ ≤ E → RowAssembly.Ready r E B t D →
                Xp.Included E →
              ∀ (Hl : D.ListOnOpen (fun z : e.Y => z.val) e.A.rate e.A.field e.A.exponent)
                (L : RationalRows.ListBound Hl (F.slots e.Y f.π.a)), Contains E L.ground.field →
              ∃ U₀ : ℕ → MarkedSelection.Opens D,
                let O := fun j => OrdinaryLevels.refineOpens Xp Hl (U₀ j)
                ∀ w : ∀ j, MarkedSelection.Working (O j),
                (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S) →
                TorusLevels.PhysicalPrograms ha E B t d e.g.place e.pair L hv le_rfl w
                  shape width R₀ t₀ hδ

omit [IsAlgClosed k] [NumberField f.π.F] [Algebra f.π.F ℂ] in
/-- Composition uses the exact matching and the registers of the framed issue. -/
theorem assemble (e : Setup l) :
    letI := e.g.number
    letI := e.g.arch
    ∀ K : Certificates e,
      Prefix K.chart → K.localTask → K.opensTask → K.budgetTask →
      K.packetsTask → K.matchTask → K.experimentTask → Target l := by
  let := e.g.number
  let := e.g.arch
  intro K first loc op pay packets order trials
  refine ⟨e, ?_⟩
  intro r ha d R hd hR
  let a : StageAt e := ⟨r, ha, d, R, hd, hR⟩
  obtain ⟨u, hu⟩ := first a
  refine ⟨u.V, u.F, u.shape, u.band.width, ?_⟩
  intro t₀ ht δ hδ hδ₁
  obtain ⟨X, η, pos, disks⟩ := loc a u hu t₀ ht δ hδ hδ₁
  refine ⟨X, η, pos, ?_⟩
  intro B hX hr hv W hw
  filter_upwards [disks B hX hr hv W hw] with J hJ
  intro hj
  obtain ⟨N, hn, H, hH, multiples⟩ := hJ hj
  refine ⟨N, hn, H, hH, ?_⟩
  intro s hN htup data h Xp
  let z : LocalAt u := ⟨t₀, ht, δ, hδ, hδ₁, B, hv, W, hw, J, hj, s, data, h⟩
  obtain ⟨E₁, h₁, fields⟩ := op z (multiples s hN htup data h) Xp
  refine ⟨E₁, h₁, ?_⟩
  intro D E t hE le ready inc Hl L hc
  obtain ⟨U₀, works⟩ := fields D E t hE le ready inc Hl L hc
  refine ⟨U₀, ?_⟩
  intro _ w hs
  let q : WorkingAt z := ⟨Xp, D, E, t, hE, ready, inc, Hl, L, hc, U₀, w, hs⟩
  obtain ⟨v, hv'⟩ := pay q (works w hs)
  obtain ⟨A, ring, nontrivial, lifts, fr, hb⟩ := packets q v hv'
  let b := fr.issue
  have issued : K.Issued b :=
    ⟨hu, multiples s hN htup data h, works w hs, hv', hb, A, ring, nontrivial, lifts, fr, rfl⟩
  obtain ⟨φ, hφ⟩ := order b issued
  apply JointExperiment.physical
  exact ⟨v.Bc, v.D₀, v.C, v.cap, v.hl, v.hc, b, φ, trials b φ ⟨issued, hφ⟩⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection
