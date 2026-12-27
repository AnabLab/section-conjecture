import SectionConjecture.LogBound.MovingGates.Eval
import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.MovingGates.Substituted
import SectionConjecture.LogBound.SeedEstimates.Calibrate
import SectionConjecture.LogBound.BoundaryCosts.TreeSamples
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.GridTest
import OAI.AlgebraicGeometry.ZilberPink.Transport.Gate.FixedMesh

/-!
# The moving slice on the archimedean side

Rows S3, S6 and S10 of the log bound work list (#2098). The moving wires keep
the full algebraic family (route, markings, substitution and passive arguments)
through substitution and evaluation. Only the two active exponents are grouped,
and only on the archimedean side, with values in `Fleet Bool ℂ`, the branch
`PrescribedBranch ℂ` and the embedding `RingHom.id ℂ`. This is parallel to
`Program`, which needs a number field and an embedding.

* `Wire`: H5 and H7 on one band. `Wire.reads` evaluates the full gate under
  absolute convergence (`Wet`), and `wet_of_room` gives that from the room.
* `RestrictionGoal` (S3, open): a two-angle realization `Slice` of the
  evaluated full gate in both directions.
* `rates_of_room` (S6): the rates of the moving wires from the room.
* `fleet`, `signal_at`: the gate evaluation of the slices, and its signal.
* `ModulusGoal` (open): a gate modulus uniform over the replica schedule.
* `calibrate`: the conditional `Budget.calibrate` call over `ℂ`.
* `columns` (S10).
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport Adapter Puiseux MarkedCharts MovingGates
open scoped Grid Alphabet Matrix.Norms.L2Operator

/-- H5 and H7 on a single band. The actual route can have many pages.
The base, formal sheets, substitution and passive arguments are fixed before n. -/
structure Wire (L : TensorBand) (ℓ : PrescribedBranch ℂ) (σ : qbar →+* ℂ) where
  S : Bottom
  U : Coords S
  M : MarkedChart S
  r : Route S Unit
  fit : r.Fit M
  laws : M.frame.Laws
  γ : r.Markings M U
  A : Type
  [fin : Fintype A]
  [dec : DecidableEq A]
  s : Subst U.Var A qbar
  w : MovingGates.Ink U.Var
  v : MovingGates.Ink A
  e : A → ℕ+
  lit : Lit w r γ
  fits : s.Fits (rootOrders M U) e none w v
  js : some 0 ∉ s.moved
  axis : Bool ↪ A
  sample : axis true = s.ι (some 0)
  cusp : axis false = s.ι none
  orders : ∀ b, e (axis b) = ℓ.e b
  W : A → ℝ
  scale : ∀ b, W (axis b) = ℓ.S b
  phase : A → Circle
  C : ℕ
  ρ : ∀ l i, M.G →* Equiv.Perm (L.area l i)
  shear : ∀ l i, Fin (r.n + 1) → Equiv.Perm (L.area l i)

attribute [instance] Wire.fin Wire.dec

namespace Wire

variable {L : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ} (p : Wire L ℓ σ)

def palette (θ : Spin) : p.A → ℂ :=
  Puiseux.tint p.e p.W (Function.update (Function.update p.phase (p.axis true) (θ true))
    (p.axis false) (θ false))

theorem active (θ : Spin) (b : Bool) :
    p.palette θ (p.axis b) = Puiseux.tint ℓ.e ℓ.S θ b := by
  have h : p.axis true ≠ p.axis false := p.axis.injective.ne (by decide)
  cases b <;> simp [palette, Puiseux.tint, rad, p.scale, p.orders, h]

theorem rooted (i : Fin (p.r.n + 1)) (y : p.M.F.A) : (p.γ i).1 y ∈ p.s.Rooted :=
  (p.lit i).2.rooted p.s p.fits.kept y

def marks (i : Fin (p.r.n + 1)) : p.M.F.A →+* Puiseux p.A qbar :=
  substMarking p.s (p.γ i).1 (p.rooted i)

def full (l : ℕ → ℕ) (i D : ℕ) : Air p.A qbar (L.box l i D) :=
  gate HahnSeries.C (p.ρ l i) D (p.C*D) (p.shear l i) p.marks

def actual : L.Signal :=
  fun θ l i D => evalM σ (p.palette θ) (p.full l i D).val

def Wet : Prop := ∀ θ j f, Absolute σ (p.palette θ) (p.marks j f)

theorem reads (wet : p.Wet) (θ : Spin) (l : ℕ → ℕ) (i D : ℕ) :
    p.actual θ l i D =
      (gate σ (p.ρ l i) D (p.C*D) (p.shear l i)
        (evalMarkings σ (p.palette θ) (wet θ))).val :=
  evalM_gate σ (p.palette θ) (p.ρ l i) D (p.C*D) (p.shear l i) (wet θ)

/-- A two-angle realization for the archimedean calculation only.
The matching equations concern the full formal leaf, in both directions. -/
structure Slice where
  g : ∀ l i D, Air Bool ℂ (L.box l i D)
  ok : ∀ θ l i D, (ℓ.port (RingHom.id ℂ) θ).Qualified (g l i D)
  fwd : ∀ θ l i D, (ℓ.port (RingHom.id ℂ) θ).evalM (g l i D).val = p.actual θ l i D
  rev : ∀ θ l i D, (ℓ.port (RingHom.id ℂ) θ).evalM (g l i D)⁻¹.val =
    evalM σ (p.palette θ) (p.full l i D)⁻¹.val

/-- S3. Group the Laurent series of the two undoubled products, then double. -/
def RestrictionGoal : Prop := p.Wet → Nonempty p.Slice


/-- S6. Test each full axis at the actual embedding. The margin is for movement
of the two angles. It is independent of the label action. -/
def Room : Prop := ∀ j, p.v.h (Transport.Port.arch σ) j < p.W j

theorem wet_of_room (h : p.Room) : p.Wet := by
  intro θ i f
  have q : Lights p.v p.e (p.s.ι none) p.marks := p.lit.subst p.fits
  obtain ⟨u,hu,b⟩ := (q i).2
  obtain ⟨m,o,hb⟩ := b f
  have H := (hb (Transport.Port.arch σ) 0).quote
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hu.center, Transport.Port.arch,
    Arith.Emb.cHom_ofCompleted] at H
  exact H.bulk.absolute_arch rfl H.pole (z := p.palette θ) (r := p.W)
    ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩ (fun j => (h j).le) () ()

theorem compatible (l : ℕ → ℕ) (i D : ℕ) :
    (p.full l i D).val =
      (gate HahnSeries.C (p.ρ l i) D (p.C*D) (p.shear l i)
        (fun j => (p.γ j).1)).val.map p.s.run :=
  (gate_subst p.s (p.ρ l i) D (p.C*D) (p.shear l i) p.rooted).symm

theorem compatible_inv (l : ℕ → ℕ) (i D : ℕ) :
    (p.full l i D)⁻¹.val =
      (gate HahnSeries.C (p.ρ l i) D (p.C*D) (p.shear l i)
        (fun j => (p.γ j).1))⁻¹.val.map p.s.run :=
  (gate_inv_subst p.s (p.ρ l i) D (p.C*D) (p.shear l i) p.rooted).symm

/-- A single charge for both directions, uniform in the remaining two angles. -/
def Rates {k : ℝ} (a : ThermalData k) (η cost : ℝ) : Prop :=
  ∀ n, ∀ᶠ i in a.c.pod.b.U, ∀ θ,
    let l := TensorBand.span n
    let D := TensorBand.tone k η n i
    let B := Real.exp (cost * uMac k n / a.c.pod.b.t i)
    ‖p.actual θ l i D‖ ≤ B ∧ ‖evalM σ (p.palette θ) (p.full l i D)⁻¹.val‖ ≤ B


def tariff : ℝ := (30 * p.r.n * (p.C + 1) : ℕ) *
  (p.v.s (Transport.Port.arch σ) + ℓ.S false)

theorem rate_bound (h : p.Room) :
    ∃ F : ℝ, ∀ θ l i D,
      ‖p.actual θ l i D‖ ≤ Real.exp (F + p.tariff * D) ∧
      ‖evalM σ (p.palette θ) (p.full l i D)⁻¹.val‖ ≤ Real.exp (F + p.tariff * D) := by
  have q : Lights p.v p.e (p.s.ι none) p.marks := p.lit.subst p.fits
  obtain ⟨f, hf⟩ := tag_gate_allLabels q p.C
  refine ⟨f.2 (Transport.Port.arch σ) + ℓ.S false * f.1, ?_⟩
  intro θ l i D
  let u := f + p.v.tick (30 * p.r.n * ((p.C + 1) * D))
  have read (A : Matrix (L.box l i D) (L.box l i D) (Puiseux p.A qbar))
      (ha : MovingGates.Tag p.v p.e (p.s.ι none) u A) :
      ‖evalM σ (p.palette θ) A‖ ≤
        Real.exp (f.2 (Transport.Port.arch σ) + ℓ.S false * f.1 + p.tariff * D) := by
    have H := ha (Transport.Port.arch σ)
    rw [Transport.Port.arch, Arith.Emb.cHom_ofCompleted] at H
    have h0 := H.bulk.op_le_arch rfl H.pole (z := p.palette θ) (r := p.W)
      ⟨fun _ => (norm_tint ..).le, fun _ _ => norm_tint ..⟩ (fun j => (h j).le)
    rw [depth_pin, ← p.cusp, p.scale] at h0
    refine h0.trans (le_of_eq (congrArg Real.exp ?_))
    let t := 30 * p.r.n * ((p.C + 1) * D)
    change (f.2 (Transport.Port.arch σ) + (t : ℝ) * p.v.s (Transport.Port.arch σ)) +
      ℓ.S false * ((f.1 + t : ℕ) : ℝ) = _
    unfold t tariff
    push_cast
    ring
  exact ⟨read _ (hf (p.ρ l i) (p.shear l i) D).1, read _ (hf (p.ρ l i) (p.shear l i) D).2⟩

def charge (H η : ℝ) : ℝ := ((1 + 2 * H) * η) * √2

theorem rates_of_room {k H η : ℝ} (a : ThermalData k)
    (h : p.Room) (hk : 1 < k) (he : 0 < η) (hH : 0 ≤ H) (pay : p.tariff ≤ H*k) :
    p.Rates a η (charge H η) := by
  obtain ⟨F, hf⟩ := p.rate_bound h
  intro n
  have ht := VolumeComparison.tick_tendsto.mul_const F
  rw [zero_mul] at ht
  filter_upwards [a.c.free (ht.eventually (ge_mem_nhds (mul_pos he (signal_pos hk n)))),
    a.c.free (ModeEstimates.tones_step hk he n)] with i hi hn θ
  have hp := VolumeComparison.tick_pos i
  let D := TensorBand.tone k η n i
  have hu : VolumeComparison.tick i * (D : ℝ) ≤ 2 * η * (signal k n / k) := hn.2.le
  have cost : F + p.tariff * D ≤ charge H η * uMac k n / a.c.pod.b.t i := by
    rw [a.c.tick, le_div_iff₀' hp, charge, uMac, mul_assoc, mul_div_cancel₀ _
      (by positivity : Real.sqrt 2 ≠ 0)]
    have hk0 := zero_lt_one.trans hk
    calc
      _ ≤ η * signal k n + H*k * (2*η*(signal k n/k)) := by
        rw [mul_add, mul_left_comm (VolumeComparison.tick i)]
        exact add_le_add hi (mul_le_mul pay hu (by positivity) (by positivity))
      _ = _ := by field_simp
  exact ⟨(hf θ _ _ _).1.trans (Real.exp_le_exp.mpr cost),
    (hf θ _ _ _).2.trans (Real.exp_le_exp.mpr cost)⟩

end Wire

variable {k η : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}

abbrev Family (ι : B → Type) [∀ z, Finite (ι z)] (p : Plan R N)
    (ℓ : PrescribedBranch ℂ) (σ : qbar →+* ℂ) :=
  ∀ z, Wire (band ι p z) ℓ σ

variable (r : Family ι p ℓ σ) (g : ∀ z, (r z).Slice)

def fleet (k η : ℝ) :
    ∀ n, (counter k (melodies k η) n).GateEvaluation (p.inputsOf ι) (Fleet Bool ℂ) :=
  fun n z i => (g z).g (TensorBand.span n) i (TensorBand.tone k η n i)

variable (a : ThermalData k)

theorem signal_at (z : B × Fin N) (wet : (r z).Wet) {cost : ℝ}
    (hr : (r z).Rates a η cost) :
    SignalAt a ℓ (RingHom.id ℂ) (fleet r g k η) z (r z).actual cost := by
  refine ⟨?_, fun n θ i => (g z).ok θ _ i _, fun n θ i => (g z).fwd θ _ i _⟩
  intro n
  filter_upwards [hr n] with i hi θ
  have h := (g z).ok θ (TensorBand.span n) i (TensorBand.tone k η n i)
  refine ⟨⟨⟨h.1, ValuationType.on_arch.mpr ?_⟩, ⟨h.2, ValuationType.on_arch.mpr ?_⟩⟩, ?_⟩
  · rw [fleet, (g z).fwd]
    exact (hi θ).1
  · rw [fleet, (g z).rev]
    exact (hi θ).2
  · rw [fleet, (g z).fwd, (r z).reads wet, det_gate, norm_one]


variable [OriginalSpaceLaws] [Arena.Facts]

/-- New analytic task. The modulus can depend on the fixed chart, k and
the passive arguments. It must be uniform over the entire replica schedule. -/
def ModulusGoal (η : ℝ) : Prop :=
  1 < k → 0 < η → (∀ z, (r z).Room) →
    GateModulus a.c ℓ (RingHom.id ℂ) (fleet r g k η)

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

local notation "idC" => RingHom.id ℂ

theorem calibrate {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A} {J T A ε e δ D H G t : ℝ} {L : ℕ} {temp : Therm}
    {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {m : SampleProduct ι R Y} {q : Probe Y}
    (v : Budget ι N T J A ε)
    (hJ : 0 ≤ J) (hT : T = temp.width) (hk : 1 < k) (he : 0 < η) (ready : Ready k m p)
    (hr : J ≤ H) (hw : ∀ z, width (p.M ι z) ≤ H * Real.log k)
    (ha : 0 ≤ A) (hm : max (J ^ 2) ((J + T) ^ 2) * H ≤ A ^ 2)
    (he' : 0 < e) (hu : e ≤ 1) (tiny : 264 * (A+1) * e ≤ v.τ ^ 2)
    (balance : ShearCalibration.Balance a.c.fuel temp L D H (e/5) δ η)
    (room : ∀ z, (r z).Room) (hG : 0 ≤ G) (pay : ∀ z, (r z).tariff ≤ G*k)
    (cost : Wire.charge G η ≤ min e δ)
    (modulus : GateModulus a.c ℓ idC (fleet r g k η))
    (loops : ∀ z θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair
        (register ℓ idC (fleet r g k η) I song J T z) θ temp L D e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, (r z).actual θ (TensorBand.span n) i
        (TensorBand.tone k η n i) = (u n i).val)
    (vertical : ∀ z, Adapter.volume (band ι p z) J T k ≠ 0 →
      Adapter.Sight (band ι p z) (k := k) η J T (r z).actual (2 * (4 * (A+1) * e))) :
    ScaledContinuity a.c ℓ idC (fleet r g k η) (v.invoice.order k m p) q J t ∧
      ∀ z, Tests (register ℓ idC (fleet r g k η) I song J T z) I.season.L A v.τ := by
  apply v.calibrate hJ hT he ready hr hw ha hm he' hu tiny balance modulus
  intro z
  exact ⟨_, _, cost, signal_at r g a z ((r z).wet_of_room (room z))
    ((r z).rates_of_room a (room z) hk he hG (pay z)), loops z, vertical z⟩



section S10

open ShiftedLattice Window Pitch.Stock SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks BoundaryCosts.Physical FinitePanels
local instance : InterpolationSystem := recovery.sky

variable {P d : ℕ} {w : Regime} {γ : Type}
    {c : ProductDisks.Chart w k P d} (b : Factors c) (z : UnitAddTorus (Fin d))
    (E : SignalTerms.Tree γ) (f f₀ : γ → Circle → c.s.P c.X)
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {Y : Type}
    [PeriodBounds.Alphabet Y] [AddCommGroup Y]

local notation "turns" => fun i j => c.α z * c.τ i * sample j

omit [Arena.Facts] in
/-- S10 on one marking, with the already chosen physical matrices M,
the already chosen replicas and the same fleet as in calibrate.
The producer must supply placed on every through-cloud column. -/
theorem columns
    (prep : SeedPreparation (p.inputsOf ι) Y) (q : Probe Y) (J t : ℝ)
    (n : ℕ) (ε : ℝ) (θ : Circle → Spin)
    (put : (fest I (melodies k η)).hall prep n → c.s.P c.X)
    (moves : ∀ u, c.f z u = put (Aface ℓ idC (fleet r g k η) prep q J t I n (θ u)))
    (meal : ∀ u, E.value (fun l => f₀ l u) =
      put ((fest I (melodies k η)).serve (act ℓ idC (fleet r g k η) I (θ u)) prep.meal n))
    (x : γ → Hall c.F.C (c.X ◇ b.t.reg))
    (u : γ → Batch.Index c.w.all → (c.X ◇ b.t.reg) ⇝ (c.X ◇ b.t.reg))
    (v : γ → (c.w.Belt c.F ◇ c.X ◇ b.t.reg) ⇝ (c.w.Belt c.F ◇ c.X ◇ b.t.reg))
    (M : γ → ∀ i, c.w.all i →
      Matrix ((c.X ◇ b.t.reg) i) ((c.X ◇ b.t.reg) i) ℂ)
    (hu : ∀ l j i, (u l j).mat i = M l i (j i))
    (hv : ∀ l i, (v l).mat i = OAI.Analysis.MatrixNorm.rowBlockDiagonal (M l i))
    (hx : b.x = E.value fun l => run (v l) (hallO c.F.C (c.w.Belt c.F) ⊠ x l))
    (hf : ∀ l, Continuous (f l))
    (placed : ∀ l j, c.s.place b.t (run (u l j) (x l)) =
      pick c.F.b.U c.w.all (turns) (f l) j)
    (pre₀ : γ → c.s.P c.X)
    (carry : ∀ l u, dist (f l u) (f₀ l u) ≤ dist (c.s.place b.t (x l)) (pre₀ l))
    (choose : ∀ l, dist (c.s.place b.t (x l)) (pre₀ l) ≤ ε / 32 * signal k n) :
    Nonempty (b.TreeSamples z E f) ∧
      (∀ u, E.value (fun l => f₀ l u) = c.f z u) ∧
      ∀ l u, dist (f l u) (f₀ l u) ≤ ε / 32 * signal k n := by
  refine ⟨⟨Factors.TreeSamples.of_gates x u v M hu hv hx hf placed⟩, ?_,
    fun l τ => (carry l τ).trans (choose l)⟩
  intro τ
  rw [moves τ, Aface_eq, meal τ]

end S10


end SectionConjecture.LogBound.SeedEstimates.ArchSlice

