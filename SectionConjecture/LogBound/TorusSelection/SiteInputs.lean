import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.TorusSelection.PriceCert
import SectionConjecture.LogBound.PriceChange.RoleSlots

/-!
# Prices on the cuts of the seed model

For the budget in `Coverage.assemble`. The scalar tolerance is the one
in the prices of the site. The grid margin is determined separately by
the local error. Both charts use the same ordinary and private slots.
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
variable [Algebra f.π.F ℂ]

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

open CostedLists SeedEstimates PricePlan PriceChange
open TourFormats.ScalarBills MarkedDraws JointPlan.Centres OperandLetters
attribute [local instance] ListTerms.finite ListTerms.tails

variable [Finite ϑ] {q : WorkingAt z}

namespace ModelCert

variable (M : ModelCert r C Ls F Menus C₀ q)

/-- The trace is taken in the region cut out for the two readings. -/
def zone (j : ℕ) : TraceRows.Region f.π.a :=
  ((M.site.requirements.prependCut M.U).prependCut M.V).region q j

local notation "Δ" => Division.Slots e.Y e.Y f.π.a

/-- Start the envelope at the size of the arc layout or the larger
format already required on this open. The common chart uses a subset. -/
def charges (j : ℕ) (format terminal K : ℝ) : Charges q j where
  τ := Empty
  terminal := terminal
  K := max 1 K
  floor := 0
  base := {
    order := M.site.ord
    tolerance := min z.δ (M.site.S.b.uniform_eq e.gen ℂ_[p]).choose
    positive := lt_min z.hδ (M.site.S.b.uniform_eq e.gen ℂ_[p]).choose_spec.1
    env := {
      F := max (2 * (Fintype.card Δ : ℝ) + 7) format
      C := 1
      degree := 0
      one := by
        apply le_max_of_le_left
        linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card Δ)]
      nonneg := zero_le_one }
    watch := ∅
    delay := 0
    angles := fun _ _ => (2 * Fintype.card Δ + 4, 3)
    η := z.δ / 100
    hη := div_pos z.hδ (by norm_num)
    tails := Empty.elim }

/-- The same count bounds all variables for both readings, including
the three private axes. -/
theorem charge_card (j : ℕ) (format terminal K : ℝ) {T : ℝ}
    (h : (M.charges j format terminal K).base.env.F ≤ T) :
    (Fintype.card (RoleSlots.Common Δ) : ℝ) ≤ T ∧
    (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ T ∧ format ≤ T := by
  have ha : (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ T := by
    rw [RoleSlots.card_arc]
    push_cast
    exact (le_max_left _ _).trans h
  exact ⟨(Nat.cast_le.mpr (Fintype.card_le_of_embedding RoleSlots.shared)).trans ha,
    ha, (le_max_right _ _).trans h⟩

/-- One bound suffices for the scheduled comparison at either chart
and the chosen finite bound on the gates of the receiver. -/
theorem charge_tail (j : ℕ) (format terminal K : ℝ) (σ B : ℝ) :
    7 * PassiveWindows.allowance σ B / 128 ≤ (M.charges j format terminal K).K ∧
    K ≤ (M.charges j format terminal K).K := by
  refine ⟨le_trans ?_ (le_max_left 1 K), le_max_right 1 K⟩
  unfold PassiveWindows.allowance
  linarith only [min_le_left (1 : ℝ) ((σ / 2) ^ 2 / (1 + 2 * B))]

variable {s : SourceTerms} {t : ScalarFormats} {v : BudgetAt z} {r₀ : Quoted z s v}
  {bills : TourFormats.ScalarBills r₀.reservation t} {T₀ : ℝ}

/-- At the registered plan used in the packet, the receiver uses the
order and tolerance of the site, with the same allocation for every
alternative. This works after raising the envelope and the delay. -/
theorem charge_plan (j : ℕ) (format terminal K : ℝ) (env : Envelope)
    (book : Booked bills T₀) (g : PricePlan a.r q.E z.B q.t (q.w j))
    (issued : let T := ((M.charges j format terminal K).withEnvelope env).lists book
      let n := Prescription.limit T.sizes
      let h := T.plan.base T.Λ v.regime (max j T.floor) n
      ∃ I B, g = (h.register T.Λ v.regime n).delayFor I B) :
    g.order = M.site.ord ∧
    g.tolerance = min z.δ (M.site.S.b.uniform_eq e.gen ℂ_[p]).choose ∧
    ∀ i P, Nonempty (RoleSlots.Slots Δ (g.angles i P).1 (g.angles i P).2) := by
  obtain ⟨I, B, eq⟩ := issued
  subst g
  exact ⟨rfl, rfl, fun _ _ => ⟨RoleSlots.Slots.ofCard le_rfl le_rfl⟩⟩

/-- The lower bound in the price input still holds for the actual
count of each layout after both increases of the format. -/
theorem charge_format (j : ℕ) (format terminal K : ℝ) (env : Envelope)
    (book : Booked bills T₀) (g : PricePlan a.r q.E z.B q.t (q.w j))
    (h : (M.charges j format terminal K).base.env.F ≤ env.F)
    (fits : let T := ((M.charges j format terminal K).withEnvelope env).lists book
      T.plan.Fits T.Λ v.regime (max j T.floor) (Prescription.limit T.sizes) g) :
    (Fintype.card (RoleSlots.Common Δ) : ℝ) ≤ g.env.F ∧
    (Fintype.card (RoleSlots.Arc Δ) : ℝ) ≤ g.env.F ∧ format ≤ g.env.F := by
  apply M.charge_card j format terminal K
  exact h.trans ((le_max_left env.F (book.ceiling terminal)).trans
    ((le_max_left _ _).trans fits.format))

variable [NumberField f.π.F]

/-- Concrete inputs at the model's cuts. The coefficient of the error
axes is the power threshold. The H time order is fixed separately from
the order of the approximation on the disk. -/
def inputs (cert : PriceCert v s t)
    (T₀ format terminal K : ℕ → ℝ) (rates : ℕ → PacketRates)
    (time : ℕ) (bottom : ℕ+) (limits : WireLimits)
    (Emax : ℕ → ℝ → ℝ)
    (δ₀ c₀ : ℝ) (hδ : 0 < δ₀) (hc : 0 < c₀)
    (pick : ∀ j (g : PricePlan a.r q.E z.B q.t (q.w j)) (i : ℕ), g.threshold ≤ i →
      Packet a.r q.E q.D z.B (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W
        q.t i (q.w j).w.q → Request (2 * f.π.a) a.d → g.Active → Choices s.formats t) :
    PriceInputs q cert where
  T₀ := T₀
  w j := M.charges j (format j) (terminal j) (K j)
  rates := rates
  r₀ := time
  bottom := bottom
  limits := limits
  ε := M.site.ε
  hε := M.site.hδ'.trans M.site.hlt
  bound := δ₀
  Emax := Emax
  R := M.zone
  C := δ₀
  c₀ := c₀
  hC := hδ
  hc := hc
  pick := pick

end ModelCert
end Coverage
end
end SectionConjecture.LogBound.TorusSelection
