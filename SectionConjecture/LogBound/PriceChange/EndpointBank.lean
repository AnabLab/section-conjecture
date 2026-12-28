import SectionConjecture.LogBound.PriceChange.BeltForms
import SectionConjecture.LogBound.TraceCharts.PreparedEndpoint
import SectionConjecture.LogBound.PriceChange.HComponents
import SectionConjecture.LogBound.PriceChange.RcvStore
import SectionConjecture.LogBound.TraceCharts.AssignedEndpoint
import SectionConjecture.LogBound.PriceChange.BeltPage
import SectionConjecture.LogBound.PriceChange.HTemplate
import SectionConjecture.LogBound.PriceChange.EndpointInputs

/-!
# The priced H array at the end of the ordinary path

Trmean 217–268. The unprepared moving matrix at an address is the belt of its whole
collected page. Both scalar variables are fixed on the common chart.
The preparation and the two cuts are those of the original bank.
Use the same graph and templates after replacing the terminal actions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison Puiseux Groups
open Schanuel Presentation Circuit CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels Schanuel.Pairing FullRows LeafLinks LeafPlacement LeafTemplates
open BoundaryCosts.Physical LeafGates ArchOutput
open scoped Alphabet Classical

local instance endBankSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

namespace SeedEstimates.ArchSlice

open OAI.AlgebraicGeometry.ZilberPink
open Seating Arena SeedCompilation Transport Adapter ShiftedLattice ShearCalibration AnnularComparison
open Schanuel.ThermalPrice PriceChange PriceBounds
open scoped Grid

attribute [local instance] mask_full Sampling.full

open OperandSheets CostedLists PriceRows MarkedCatalogue

variable {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {k J α η' : ℝ} (v : Moving ι k J α) (η : ℝ) (s : Program k η' J α)

variable (n : ℕ) (M : Reg ℕ)
    {g N : ℕ} {Λ : Trace.Basis g} {U : Set (Trace.Space g)}
    (G : TraceCharts.GraphData g Λ U N) [NeZero N] [NeZero G.w] (d : ℕ → ℕ) [∀ i, NeZero (d i)]
    {R : Type} {m m' : Menu} (hm : v.prep.meal.menu = m) (hm' : s.prep.meal.menu = m')
    {t C ζ : ℝ} {r : R → List ℝ} (fit : Fits (Sum.elim (pairSites k m m') r) t)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (K : ℝ) (hz : 0 < ζ)
    (D : DigitLayout (v.page η n) M (scalarPage s n) (pairSites k m m') r)
    (hw : ((v.page η n).prod (M.prod (scalarPage s n))).Dyadic)
    (i : ℕ)

local notation "design₀" => pairDesign fit F q hc K hz
local notation "X₀" => v.page η n
local notation "Y₀" => scalarPage s n
local notation "time₀" => VolumeComparison.tick i

local notation "bank₀" => hBank v η s n M G.w d fit F q hc K hz D hw i

variable {A : Type} [Fintype A] (p : A → HRead v) {Y L : Type} [Fintype Y]
    [Field L] [NumberField L] (b : ∀ j, (p j).moving.Chart Y)
    (φ : L →+* qbar) (u : A → Air Y L (M i × scalarPage s n i))
    {depth : Y → ℕ+} (S : Y → ℝ) (last : GrowthBudget L depth)
    {c₀ : RowLaws.Parameters} (slot : Y ↪ Fin (c₀.ordinary + c₀.privateDim)) (wind : Y → ℕ+) (shift : Y → Circle)
    (order : Fin N ≃ A × Fin G.w)

open OperandLetters PlacementMean

open RowLaws InternalSheets TraceCharts Topology MovingGates SignedSamples Pivot TraceRows

variable (ξ : Bool ↪ Y)
local notation "entry₀" => hLetter v η s n M G.w d hm hm' fit F q hc K hz D hw i p b (fun _ => ξ)

attribute [local instance] Banks.finite Banks.field Banks.number Banks.ports
attribute [local instance] SignedSamples.GateBlock.fintype SignedSamples.GateBlock.field SignedSamples.GateBlock.number

local notation "charge₀" => cutbackPrice η (fun j => HRead.moving (p j))
    (fun j => HRead.scalar s (p j)) b (fun _ => ξ) φ n i last
local notation "temp₀" => rowTemplate v η s n M G.w d hm hm' fit F q hc K hz D hw i p b ξ
local notation "pages₀" => Reg.prod X₀ (M.prod Y₀)
local notation "leg₀" => FixedPorts.leg pages₀ G.w d t time₀ q i

local notation "output₀" => lastRows (c₀ := c₀) v η s n M G.w d hm hm' fit F q hc K hz D hw i p b
  φ u S last slot wind shift order ξ

variable {hk : 2 ≤ k} {j : ℕ} {cap strike : ℝ} {env : Envelope}
    (a₀ : A) (dir : Bool) (hU : IsOpen U)
    (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
    (hρ : ∀ f, ∀ z ∈ U, AnalyticAt ℂ (fun z => G.ρ z f) z)
    (Z : (G.D →+* ℂ) → Fin G.w → Fin (G.w * d i) →
      Tags (counter k (melodies k η) n) i (v.p.inputsOf ι) ℂ)
    (hZ : ∀ (V : Set (Trace.Space g)), IsOpen V → V ⊆ U →
      ∀ Q : Trace.Space g → G.D →+* ℂ,
      (∀ z ∈ V, (∀ f, Q z (algebraMap G.R G.D f) = G.ρ z f) ∧
        ∀ f, AnalyticAt ℂ (fun w => Q w f) z) →
      ∀ w l y, Holo V fun z => (Z (Q z) w l y).val)

variable (p₀ : ℕ) {δ : ℝ}

local notation "level₀" => units hk i j
local notation "sig₀" => PeriodBounds.signal k j
local notation "terms₀" a => alignTerm p₀ δ (GatedTrees.Pair.term (OperandLetters.Design.pair design₀) sig₀ a)
local notation "radii₀" a => align p₀ δ (GatedTrees.Pair.radius (OperandLetters.Design.pair design₀) sig₀ a)

set_option maxHeartbeats 400000 in
/-- One complex cover. Only the moving tags depend on the joint
marking. The actual field, root orders and phases of each endpoint
will be supplied in the assignment below. -/
def collectedCover (τ : qbar →+* ℂ) (z : Bool → ℂ)
    (hscalar : ∀ c, AbsoluteGate τ z (((entry₀) a₀ c).gS))
    (fallback : Fin G.w → Stack.Window (bank₀).bank (level₀).lam
      (Branch.compile (terms₀ (!dir)))
      (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir)))) :=
  G.leafCover (B := (bank₀).bank) ((temp₀) a₀)
    (fun δ w c _ _ => v.beltValue η n i hm c.1.1 (Z δ w))
    (fun _ c _ _ => evalUnit τ z (((entry₀) a₀ c.1).gS) (hscalar c.1))
    (fun w c => (bank₀).prep w (.inr c.1) c.2) leg₀
    (bank₀).present (bank₀).future (fun _ => radii₀ (!dir)) (fun _ => radii₀ dir)
    ((level₀).R * strike) fallback hU hgen hρ
    (fun V hV hVU Q hQ w c _ _ =>
      v.beltValue_holo η n i hm c.1.1 V (fun z => Z (Q z) w) (hZ V hV hVU Q hQ w))

local notation "cover₀" => collectedCover (hk := hk) (j := j) (strike := strike) (p₀ := p₀) (δ := δ)
  v η s n M G d hm hm' fit F q hc K hz D hw i p b ξ a₀ dir hU hgen hρ Z hZ

variable {ι₀ : Type} (x : PriceRows.Arch c₀ i ι₀)

local notation "τ₀" => Prod.snd (Prod.fst (Prod.fst x))
local notation "θ₀" => RowLaws.Angles.tint
  (Angles.ofVars (o := c₀.ordinary) (d := c₀.privateDim) slot wind shift)
  (Equiv.symm (Fintype.equivFin Y)) (Prod.fst (Prod.snd (Prod.fst x)), Prod.snd x)
local notation "point₀" => Puiseux.tint depth S θ₀

set_option maxHeartbeats 400000 in
/-- The endpoint reads the actual marked block at its raw strike.
Each position uses its own moving wire family and the shared sheet
in the window selected by the second projection of the issued order. -/
private theorem collected_at_grid
    (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (weight₀ Z₀ : ℝ) (one₀ : 1 ≤ Z₀) (size₀ : ℕ) (pos₀ : 0 < N)
    (grid : Fin N → RowData Y L)
    (bounds : ∀ a, ((grid a).mark false ((level₀).R * strike)).Bounded (level₀)
      weight₀ S (charge₀) (rowScalarBudget L depth (grid a).u (grid a).v) size₀)
    (hgrid : ∀ a, grid a = ((((output₀) T).row a).gridSheet p₀ δ sig₀ dir).data)
    (ax : Bool ↪ Y) (hax : ∀ a, (b a).axis = ax) (he : ∀ a, depth = (b a).e)
    (routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ a y, ((p a).moving.r y).InputsOver φ)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he' : depth ∘ ξ = CompositeHeights.mesh s.P.e)
    (estimates : ∀ a : A, ∃ price : GrowthBudget L depth,
      (∀ c, Stored φ price (((entry₀) a c).gM)) ∧
      ∀ y, price.h none ((τ₀).comp φ) y < S y)
    (z₀ : Bool → ℂ) (hz₀ : point₀ ∘ ξ = z₀)
    (hscalar : ∀ c, AbsoluteGate τ₀ z₀ (((entry₀) a₀ c).gS))
    (fallback : Fin G.w → Stack.Window (bank₀).bank (level₀).lam
      (Branch.compile (terms₀ (!dir)))
      (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir))))
    {V V₀ : Set ℂ} (ho : IsOpen V) (hc' : Convex ℝ V) (h₀ : 0 ∈ V) (h₁ : 1 ∈ V)
    (path : ℂ → Trace.Space g) (hp : DifferentiableOn ℂ path V) (hps : Set.MapsTo path V U)
    (Q : Fin N → ℂ → G.D →+* ℂ) (hV : V₀ ∈ 𝓝 0)
    (hQ : ∀ a f, ContinuousOn (fun z => Q a z f) V₀)
    (ha : ∀ z ∈ V₀, ∃ e : Fin N ↪ OAI.NumberTheory.Transcendence.Sol (G.ρ (path z)) G.D × Fin G.w,
      ∀ a, (e a).1.toRingHom = Q a z ∧ (e a).2 = (order a).2)
    (hray : ∀ a : Fin N, ∀ (y : B × Fin v.N) (l : Fin (G.w * d i)), ∀ᶠ z : ℂ in 𝓝 0,
      let a' := (order a).1
      let u' := ordinaryRay (beltAxes ((p a').moving.r y).axis)
        (FourierPump.read (ax true) (ax false) 1 point₀ l (0 : Fin 1) ∘ (b a').wire y) z
      let g' := ((p a').moving.r y).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate τ₀ u' g', Z (Q a z) (order a).2 l y = evalUnit τ₀ u' g' h) :
    ((cover₀) τ₀ z₀ hscalar fallback).Assigned
      (MarkedRows.ofRows (hk := hk) (b := i) (j := j) (q := (level₀).R * strike)
        depth φ S weight₀ Z₀ one₀ (charge₀) size₀ pos₀ grid bounds slot wind shift) x (terms₀ dir) (path 1) := by
  let idx (a : Fin N) := (order a).2
  let pos (a : Fin N) := (order a).1
  let mv := fun a (c : Address (design₀).I (design₀).q) => ((entry₀) (pos a) c.1).gM
  let sc := fun (c : Address (design₀).I (design₀).q) => ((entry₀) a₀ c.1).gS
  have hs (a : A) := hLetter_stored v η s n M G.w d hm hm' fit F q hc K hz D hw i p b
    (fun _ => ξ) φ last a (he a) he'
    ((p a).moving.chart_stored η (b a) φ n i (routes a) (inputs a) hm)
    (s.scalar_stored φ n i family hr own cover hm')
  let price (a : A) : GrowthBudget L depth := (estimates a).choose
  have hst (a : A) := (estimates a).choose_spec.1
  have hstrict (a : A) := (estimates a).choose_spec.2
  have hseed (c : Address (design₀).I (design₀).q) (l r : Fin 1) :=
    scalar_singleton ξ τ₀ (sc c) z₀ (hscalar c.1) point₀ hz₀ ax
      ((τ₀) (φ 1)) l r
  refine G.assigned_prepared (B := (bank₀).bank) (hk := hk) (j := j)
    (ζ := (1 : L)) (D := SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir)))
    (u := terms₀ (!dir))
    (v := terms₀ dir) (fun w c => (bank₀).prep w (.inr c.1) c.2) leg₀
    (bank₀).present (bank₀).future (fun _ => radii₀ (!dir)) (fun _ => radii₀ dir)
    ((level₀).R * strike) hU hgen hρ
    depth φ S weight₀ Z₀ one₀ (charge₀) size₀ pos₀ grid bounds slot wind shift x
    ξ (fun c => ((entry₀) a₀ c.1).gM) sc (fun c => ((entry₀) a₀ c.1).eM)
    (fun w c => (bank₀).prep w (.inl c.1) c.2)
    (fun δ w c _ _ => v.beltValue η n i hm c.1.1 (Z δ w))
    (fun _ c _ _ => evalUnit τ₀ z₀ (((entry₀) a₀ c.1).gS) (hscalar c.1)) fallback
    (fun V hV hVU Q hQ w c _ _ =>
      v.beltValue_holo η n i hm c.1.1 V (fun z => Z (Q z) w) (hZ V hV hVU Q hQ w))
    ho hc' h₀ h₁ path hp hps Q idx hV hQ ha mv (ax true) (ax false)
    (show IsPrimitiveRoot (1 : L) 1 from IsPrimitiveRoot.one) (ax.injective.ne (by decide))
    (fun a => T a (!dir)) (fun a => T a dir) ⟨(bank₀).bank.anchor, (bank₀).bank.anchor.property⟩
    (FixedPorts.plain_leg pages₀ G.w d t time₀ q i) ?_ ?_
    (fun _ _ => beltAxes ax) (fun a _ => price (pos a))
    (fun a c => hst (pos a) c.1) (fun a _ => hstrict (pos a)) ?_ ?_
    (fun c l r => (hseed c l r).choose) (fun _ c l r => (hseed c l r).choose_spec)
  · as_aux_lemma =>
      intro a
      refine (hgrid a).trans ?_
      rw [← hax (pos a)]
      exact arithmeticBanks_prepared_grid v η s n M G.w d hm hm' fit F q hc K hz D hw i p b φ u
        S last slot wind shift order ξ p₀ δ a₀ a sig₀ dir (T a) (hs (pos a))
  · as_aux_lemma =>
      intro a c
      rw [← hax (pos a)]
      exact template_stored v η s n M G.w d hm hm' fit F q hc K hz D hw i p b φ (charge₀) ξ
        a₀ (pos a) (idx a) (hs (pos a)) c
  · intro a c l r
    exact collected_moving_ray v η s n M G.w d hm hm' fit F q hc K hz D hw i p b ξ τ₀
      (pos a) ax (hax (pos a)) point₀ (fun z => Z (Q a z) (idx a)) (hray a)
      c.1 ((τ₀) (φ 1)) l r
  · as_aux_lemma =>
      intro c
      exact scalar_fixed ξ τ₀ (sc c) z₀ (hscalar c.1) point₀ hz₀

set_option maxHeartbeats 400000 in
/-- The endpoint reads the actual marked block at its raw strike.
Each position uses its own moving wire family and the shared sheet
in the window selected by the second projection of the issued order. -/
theorem collected_at_end [Fact p₀.Prime] (hδ : 0 < δ)
    (T : Fin N → Bool → (Block (bank₀).bank.W.gen.portLayout Y L)ˣ)
    (paid : ((output₀) T).Fits hk i j (cap + δ / (level₀).R) env) (norm weight : ℝ) (hq : |strike| ≤ cap)
    (ax : Bool ↪ Y) (hax : ∀ a, (b a).axis = ax) (he : ∀ a, depth = (b a).e)
    (routes : ∀ a, ↑(p a).moving.routeTest ⊆ Set.range φ)
    (inputs : ∀ a y, ((p a).moving.r y).InputsOver φ)
    (family : ∀ z, CuspPath.Family s.P s.o s.d (band s.ι s.p z))
    (hr : s.mesh = tateMesh family) (own : ↑s.o.2.1 ⊆ Set.range s.φ)
    (cover : ↑s.o.2.1 ⊆ Set.range φ)
    (he' : depth ∘ ξ = CompositeHeights.mesh s.P.e)
    (estimates : ∀ a : A, ∃ price : GrowthBudget L depth,
      (∀ c, Stored φ price (((entry₀) a c).gM)) ∧
      ∀ y, price.h none ((τ₀).comp φ) y < S y)
    (z₀ : Bool → ℂ) (hz₀ : point₀ ∘ ξ = z₀)
    (hscalar : ∀ c, AbsoluteGate τ₀ z₀ (((entry₀) a₀ c).gS))
    (fallback : Fin G.w → Stack.Window (bank₀).bank (level₀).lam
      (Branch.compile (terms₀ (!dir)))
      (SignalTerms.scores 1 (-((level₀).R * strike)) (Branch.compile (terms₀ dir))))
    {V V₀ : Set ℂ} (ho : IsOpen V) (hc' : Convex ℝ V) (h₀ : 0 ∈ V) (h₁ : 1 ∈ V)
    (path : ℂ → Trace.Space g) (hp : DifferentiableOn ℂ path V) (hps : Set.MapsTo path V U)
    (Q : Fin N → ℂ → G.D →+* ℂ) (hV : V₀ ∈ 𝓝 0)
    (hQ : ∀ a f, ContinuousOn (fun z => Q a z f) V₀)
    (ha : ∀ z ∈ V₀, ∃ e : Fin N ↪ OAI.NumberTheory.Transcendence.Sol (G.ρ (path z)) G.D × Fin G.w,
      ∀ a, (e a).1.toRingHom = Q a z ∧ (e a).2 = (order a).2)
    (hray : ∀ a : Fin N, ∀ (y : B × Fin v.N) (l : Fin (G.w * d i)), ∀ᶠ z : ℂ in 𝓝 0,
      let a' := (order a).1
      let u' := ordinaryRay (beltAxes ((p a').moving.r y).axis)
        (FourierPump.read (ax true) (ax false) 1 point₀ l (0 : Fin 1) ∘ (b a').wire y) z
      let g' := ((p a').moving.r y).full (TensorBand.span n) i (TensorBand.tone k η n i)
      ∃ h : AbsoluteGate τ₀ u' g', Z (Q a z) (order a).2 l y = evalUnit τ₀ u' g' h) :
    ((cover₀) τ₀ z₀ hscalar fallback).Assigned
      ((GateBlock.AtPrice.compile (M := cap) p₀ hδ (paid.price false) dir).gates.marked norm weight hq) x (terms₀ dir) (path 1) := by
  let g := (GateBlock.AtPrice.compile (M := cap) p₀ hδ (paid.price false) dir).gates
  exact collected_at_grid (p₀ := p₀) (δ := δ) (c₀ := c₀)
    v η s n M G d hm hm' fit F q hc K hz D hw i p b φ u S last slot wind shift order ξ
    a₀ dir hU hgen hρ Z hZ x T g.N (normalization norm weight)
    (one_normalization norm weight) g.R g.pos g.rows
    (fun a => (g.bound a).bounded g.one g.depth g.pit hq false)
    (paid.grid_rows (M := cap) p₀ hδ dir)
    ax hax he routes inputs family hr own cover he' estimates z₀ hz₀ hscalar fallback ho hc' h₀ h₁
    path hp hps Q hV hQ ha hray

end SeedEstimates.ArchSlice
end
end SectionConjecture.LogBound
