import SectionConjecture.LogBound.TorusLevels.BranchPlans
import SectionConjecture.LogBound.TorusLevels.PreparedTrace

/-!
# Price plans fixed before the choice of packet

Trmean 126–133 and §23.8 of the addendum. First choose a cutoff on
the finite list of decay bounds. With the resulting allowance reserve
the syntax bound and the fee, before registering the copies. Terms
can still depend on the packet, subject to the same syntax bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusLevels.PricePlan

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c} {B : Disk l.T ℂ_[p]} {t : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds
open MarkedDraws MarkedCentres PriceRows Scales TorusCharts
open MarkedCatalogue MarkedSelection Construction ProgramModes

variable [Algebra f.π.F ℂ]
  {U : Opens D} {w : Working U} {z₀ : Regime}

open Volume CostedLists

/-- Arithmetic instructions and tail bounds chosen before sampling.
The envelope sets lower bounds on the format and the logarithmic
coefficient, and fixes the degree. -/
structure Prescription (r : Stages f C₁) (E : IntermediateField f.π.F ℂ_[p])
    (B : Disk l.T ℂ_[p]) (t : ℕ) {U : Opens D} (w : Working U) (τ : Type) where
  order : ℕ
  tolerance : ℝ
  positive : 0 < tolerance
  env : Envelope
  watch : Finset D.S
  delay : ℕ
  angles : ∀ i, Packet r E D B U.W t i w.w.q → ℕ × ℕ
  η : ℝ
  hη : 0 < η
  tails : τ → Decay

namespace Prescription

variable {τ : Type} [Finite τ] (q : Prescription r E B t w τ)
  (ι : Type) [Finite ι] (z₀ : Regime) (depth N : ℕ)

/-- The price plan at a given depth. The last term in the maximum
reserves the cost of normalization for every raw window count. -/
def base : PricePlan r E B t w :=
  let v := Thresholds.choose q.tails q.hη
  { depth := depth
    order := q.order
    tolerance := q.tolerance
    positive := q.positive
    env := { q.env with
      F := max (max q.env.F N) (5 * (N * (2 * z₀.lo / z₀.hi)) / v.allowance)
      one := q.env.one.trans ((le_max_left _ _).trans (le_max_left _ _)) }
    watch := q.watch
    delay := q.delay
    angles := q.angles
    extra := Nat.card ι
    cutoff := v.mesh.M
    cutoff_pos := v.mesh.pos
    error := q.η ^ 2 / 12
    error_pos := by have := q.hη; positivity }

private theorem register_eq_of_le (g : PricePlan r E B t w) (he : g.extra = Nat.card ι)
    (hf : 5 * (N * (2 * z₀.lo / z₀.hi)) / g.allowance ≤ g.env.F) :
    g.register ι z₀ N = g := by
  have update (u : ℝ) (hu : 1 ≤ u) (e : u = g.env.F) :
      { g with extra := Nat.card ι, env := { g.env with F := u, one := hu } } = g := by
    subst u
    rw [← he]
  exact update _ (g.env.one.trans (le_max_left _ _)) (max_eq_left hf)

/-- The base plan already pays for all copies. -/
theorem register_base :
    (q.base ι z₀ depth N).register ι z₀ N = q.base ι z₀ depth N :=
  register_eq_of_le ι z₀ N _ rfl (le_max_right _ _)

/-- Data needed to use the registered terms on a prepared plan.
The tail inequalities are on the cutoff used for the actual prices. -/
structure Fits (g : PricePlan r E B t w) : Prop where
  depth_eq : g.depth = depth
  cutoff_eq : g.cutoff = (Thresholds.choose q.tails q.hη).mesh.M
  error_eq : g.error = q.η ^ 2 / 12
  small : ∀ a, (q.tails a).start ≤ g.cutoff ∧ (q.tails a).bound g.cutoff ^ 2 ≤ 2 * g.error
  fixed : g.env.F = (q.base ι z₀ depth N).env.F
  format : q.env.F ≤ g.env.F
  growth : q.env.C ≤ g.env.C
  degree_eq : g.env.degree = q.env.degree
  count : (N : ℝ) ≤ g.env.F
  fee : 5 * (N * (2 * z₀.lo / z₀.hi)) ≤ g.allowance * g.env.F
  registered : g.register ι z₀ N = g

/-- Neither the cutoff nor the price ceiling changes when the
registered plan is delayed for the trace and the calendar. -/
theorem fits_delayFor (I : ℕ) (C : ℝ) :
    q.Fits ι z₀ depth N (((q.base ι z₀ depth N).register ι z₀ N).delayFor I C) := by
  rw [register_base]
  let g := (q.base ι z₀ depth N).delayFor I C
  have hr : g.register ι z₀ N = g := register_eq_of_le ι z₀ N g rfl (le_max_right _ _)
  have hf := register.fee g z₀ N ι
  rw [hr] at hf
  exact ⟨rfl, rfl, rfl, (Thresholds.choose q.tails q.hη).small, rfl,
    (le_max_left _ _).trans (le_max_left _ _), le_max_left _ _, rfl,
    (le_max_right _ _).trans (le_max_left _ _), hf, hr⟩

/-- The two price inequalities of `PacketBlocks` for the actual terms.
Only the growth estimate with the original envelope is required. -/
theorem Fits.costs {ι : Type} [Finite ι] {z₀ : Regime} {depth N : ℕ}
    {q : Prescription r E B t w τ} {g : PricePlan r E B t w}
    (h : q.Fits ι z₀ depth N g) {d : ℕ} (T : ProgramTerms (2 * f.π.a) d g.Active)
    (hT : T.limit ≤ N) {κ G : ℝ} (hk : 1 ≤ κ)
    (hg : 5 * G ≤ q.env.C * (1 + Real.log κ) ^ q.env.degree) :
    5 * G ≤ g.env.C * (1 + Real.log κ) ^ g.env.degree ∧
    5 * (T.limit * (2 * z₀.lo / z₀.hi)) ≤ g.allowance * g.env.F := by
  constructor
  · rw [h.degree_eq]
    have := Real.log_nonneg hk
    exact hg.trans (mul_le_mul_of_nonneg_right h.growth (by positivity))
  · have hlo : 0 < z₀.lo := z₀.thresholds.choose_spec.choose_spec.1
    have hhi : 0 < z₀.hi := z₀.thresholds.choose_spec.choose_spec.2.1
    refine le_trans ?_ h.fee
    gcongr

/-- Take the largest of the prescribed syntax bounds before seeing
the actual terms. The empty family has bound zero. -/
def limit {ι : Type} [Finite ι] (m : ι → ℕ) : ℕ :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup m

/-- Supply the common bound required by `register.terms`, even when
the terms themselves are not fixed until after packet selection. -/
theorem le_limit {ι : Type} [Finite ι] {m : ι → ℕ} {h d : ℕ} {A : Type}
    {T : ι → ProgramTerms h d A} (hT : ∀ y, (T y).limit ≤ m y) (y : ι) :
    (T y).limit ≤ limit m := by
  let := Fintype.ofFinite ι
  exact (hT y).trans (Finset.le_sup (f := m) (Finset.mem_univ _))

variable [NumberField f.π.F] {O : ℕ → Opens D} {v : ∀ j, Working (O j)}

/-- Prepared lists whose depths tend to infinity for the first two fields of
`GateSequence`. Every list has one trace estimate, and all its copies
retain the original mesh cutoff and price ceiling. -/
theorem exists_prepared {τ : ℕ → Type} [∀ j, Finite (τ j)]
    (qs : ∀ j, Prescription r E B t (v j) (τ j))
    {ι : ℕ → Type} [∀ j, Finite (ι j)] (m : ∀ j, ι j → ℕ) (floor : ℕ → ℕ)
    (R : TraceRows.Region f.π.a) {C c₀ : ℝ} (hC : 0 < C) (hc : 0 < c₀)
    (Emax : ℕ → ℝ) (hz : 1 - r.window.δ / 2 ≤ z₀.βmax) :
    ∃ a : ∀ j, PreparedPlan r E B t (v j) z₀,
      Tendsto (fun j => (a j).plan.depth) atTop atTop ∧
      ∀ j, let n := limit (m j)
           let u := max j (floor j)
           let g := (qs j).base (ι j) z₀ u n
           (a j).trace = TraceBounds.ofControl R hC hc (Emax j) ∧
           (∃ I C', (a j).plan = (g.register (ι j) z₀ n).delayFor I C') ∧
           (qs j).Fits (ι j) z₀ u n (a j).plan ∧
           ∃ A > (0 : ℝ), ∀ i, (a j).plan.threshold ≤ i →
             let k : ℝ := r.round.k i
             R.Uniform r.window.toBand k C c₀ A ∧
             ∀ α σ, r.window.admits α σ → R.ContainsBoth (C * k) (c₀ * k ^ σ) := by
  let g (j : ℕ) := (qs j).base (ι j) z₀ (max j (floor j)) (limit (m j))
  choose A hA h using fun j =>
    prepare_trace (r := r) (E := E) (B := B) (w := v j) (t := t) R hC hc (Emax j) hz
  choose a ha he hr using fun j => h j ((g j).register (ι j) z₀ (limit (m j)))
  have hf (j : ℕ) : (qs j).Fits (ι j) z₀ (max j (floor j)) (limit (m j)) (a j).plan := by
    obtain ⟨I, C', h'⟩ := he j
    rw [h']
    exact fits_delayFor ..
  exact ⟨a, tendsto_atTop_mono (fun j => (le_max_left j (floor j)).trans
    (hf j).depth_eq.ge) tendsto_id, fun j => ⟨ha j, he j, hf j, A j, hA j, hr j⟩⟩

end Prescription
end
end SectionConjecture.LogBound.TorusLevels.PricePlan
