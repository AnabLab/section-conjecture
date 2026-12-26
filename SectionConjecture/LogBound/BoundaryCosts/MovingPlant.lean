import SectionConjecture.LogBound.BoundaryCosts.Plant
import SectionConjecture.LogBound.BoundaryCosts.PairedSlices

/-!
# The array of marked moving slices and their arithmetic scalar partners

Trcal 62–63 and 114–189. The entry chosen at each request, test,
lift and marking determines both its label types and its bill size.
The issuing step keeps the original marked programs available at
every entry of the array for all five readings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit CAT
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Construction BoundaryCosts Schanuel.ThermalPrice
open OAI.AlgebraicGeometry.ZilberPink
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

local instance : GlobalRecentering := GlobalRecentering.holds
local instance : Arena.Facts := Arena.Facts.holds

variable {Z : Type} {B : Z → Type} [∀ z, Fintype (B z)]
  {k η J α G : ℝ} {w : Regime} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
  {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
  {h d : ℕ} {Γ : Type} {m : Request h d → Test → ℕ+}

/-- The entry map may depend on the lift and marking. The label families
and bill sizes indexed by its values are independent of the height. -/
structure MarkedArray (a : ThermalSamples.Sample k U τ T) [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    (ι : ∀ z, B z → Type) [∀ z b, Finite (ι z b)] (w : Regime)
    (η J α : ℝ) (e : Request h d → Test → ℝ) (G : ℝ) (M : Z → ℕ)
    (entry : ∀ ν j, Γ → Fin (m ν j) → Z) where
  paired : ∀ ν j (g : Γ) (i : Fin (m ν j)), Paired a (ι (entry ν j g i))
    a.c.fuel.ink w η J α (e ν j) G (M (entry ν j g i))

namespace MarkedArray

variable {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
  [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
  {ι : ∀ z, B z → Type} [∀ z b, Finite (ι z b)]
  {e : Request h d → Test → ℝ} {M : Z → ℕ}
  {entry : ∀ ν j, Γ → Fin (m ν j) → Z}
  (v : MarkedArray a ι w η J α e G M entry)
  (ha : 0 < α)
  (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))

/-- Issue all the seeds at their common accuracy. -/
def issue : Plant a.c w α Γ m where
  I := a.c.fuel.ink
  M := melodies k η
  seed ν j g i := (v.paired ν j g i).seed ha inner

/-- The physical data for every entry, with its prescribed exponent. -/
theorem samples (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    Physical.SamplingData (a := a) ((issue v ha inner).seed ν j g i) (e ν j) :=
  (v.paired ν j g i).sampling ha inner

/-- The simultaneous shift is the compatible shift of the retained thermal sample. -/
theorem compatible : a.c.fuel.ShiftCompatibility a.c.fuel.R (issue v ha inner).I :=
  a.c.fuel.gloss

/-- The split and transported scalar targets use the same depth. -/
theorem common_depth (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.J = J ∧ s.J' = J := ⟨rfl, rfl⟩

/-- Both evaluations are the original issued gates. -/
theorem evaluations (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.g = (v.paired ν j g i).move.gates ∧ s.g' = (v.paired ν j g i).scalar.gates := ⟨rfl, rfl⟩

/-- Both preparations retain the chosen order and sampling page. -/
theorem preparations (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let s := (issue v ha inner).seed ν j g i
    s.d = (v.paired ν j g i).moving.prep ∧ s.d' = (v.paired ν j g i).scalar.prep := ⟨rfl, rfl⟩

/-- The disk estimate on the moving point of this precise array. -/
theorem spec (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    SpecAt u.moving.temp.width k (k ^ e ν j) w.C (α/16)
      (fun z r => u.moving.m.sample u.moving.temp.width (u.state z r)) s.y u.sector := by
  have h := (v.paired ν j g i).geom
  rw [(v.paired ν j g i).power] at h
  exact h

/-- Both initial caps persist, with the widths of the respective
issued programs. The scalar transported to the final point is separate. -/
theorem caps (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    Arena.Caps 0 u.moving.temp.width (s.y 0) ∧ Arena.Caps 0 u.scalar.temp.width s.y' :=
  ⟨(spec v ha inner ν j g i).caps 0 (Metric.mem_closedBall_self (Real.exp_pos _).le),
    (v.paired ν j g i).cap⟩

/-- The split targets are the ones supplied by the marked pair. -/
theorem targets (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    s.y = u.y ∧ s.y' = u.y' := ⟨rfl, rfl⟩

/-- A single cap on the two split points in the original coordinates. -/
theorem joint_caps (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j)) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    Arena.Caps 0 (max u.moving.temp.width u.scalar.temp.width) (s.y 0 ⊠ s.y') := by
  obtain ⟨hx, hy⟩ := v.caps ha inner ν j g i
  exact (hx.mono le_rfl (le_max_left ..)).pack (hy.mono le_rfl (le_max_right ..))

/-- The issued moving gates read the original marked signal at every
replica and cloud index. -/
theorem signal (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j))
    (z : B (entry ν j g i) × Fin (v.paired ν j g i).moving.N) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    SignalAt (retained a) s.ℓ s.σ s.g z (u.moving.r z).actual (Wire.charge G η) := by
  let u := v.paired ν j g i
  let p := u.move.price
  exact signal_at u.moving.r (u.moving.slices p u.move.restrict) (retained a) z
    ((u.moving.r z).wet_of_room (p.room z))
    ((u.moving.r z).rates_of_room (retained a) (p.room z) p.large u.move.paid.pos p.nonneg
      (p.pay z))

open VolumeComparison Seating Arena SeedCompilation Transport

/-- Play the issued gate at arbitrary angles through the cloud. Its
matrix at each index is the doubled transport of the evaluated markings
on the chosen wire, with the original passive angles. -/
theorem marked_matrix (ν : Request h d) (j : Test) (g : Γ) (i : Fin (m ν j))
    (z : B (entry ν j g i) × Fin (v.paired ν j g i).moving.N)
    (n : ℕ) (θ : ℕ → Spin) (t : ℕ) :
    let u := v.paired ν j g i
    let s := (issue v ha inner).seed ν j g i
    let r := u.moving.r z
    let wet := r.wet_of_room (u.move.price.room z)
    let l := TensorBand.span n
    let D := TensorBand.tone k η n t
    (s.ℓ.play a.c.pod.b s.σ θ _ (s.g n z)).mat t =
      (MovingGates.gate u.moving.σ (r.ρ l t) D (r.C * D) (r.shear l t)
        (MovingGates.evalMarkings u.moving.σ (r.palette (θ t)) (wet (θ t)))).val := by
  let u := v.paired ν j g i
  let r := u.moving.r z
  exact ((v.signal ha inner ν j g i z).matrix n θ t).trans
    (r.reads (r.wet_of_room (u.move.price.room z)) (θ t) _ _ _)

/-- Select each pair once, retaining the marking identities on the
chosen programs and the resulting seed. -/
theorem select
    (D : ∀ ν j (g : Γ) (i : Fin (m ν j)), Paired a (ι (entry ν j g i)) a.c.fuel.ink
      w η J α (e ν j) G (M (entry ν j g i)) → Seeds a.c.fuel.ink (melodies k η) w α → Prop)
    (hD : ∀ ν j g i, ∃ u, D ν j g i u (u.seed ha inner)) :
    ∃ v : MarkedArray a ι w η J α e G M entry,
      ∀ ν j g i, let s := (issue v ha inner).seed ν j g i
        D ν j g i (v.paired ν j g i) s ∧ Physical.SamplingData (a := a) s (e ν j) := by
  choose u hu using hD
  exact ⟨⟨u⟩, fun ν j g i => ⟨hu ν j g i,
    samples (entry := entry) (ι := ι) (M := M) ⟨u⟩ ha inner ν j g i⟩⟩

/-- Selection on one uniform event. The lifts, marking counts and
sampling exponents can all vary with the height. -/
theorem eventually_select {X : Type} {F : Filter X} {ks : X → ℝ}
    {Us : X → Ultrafilter ℕ} {τs : X → ℕ → ℕ}
    {Ts : ∀ x i, Thermal (VolumeComparison.tick (τs x i))}
    (smp : ∀ x, ThermalSamples.Sample (ks x) (Us x) (τs x) (Ts x))
    [∀ x, (smp x).c.fuel.Policy] [∀ x, Fact (FlagTests.FlagTemplateLaws (smp x).c.fuel.C)]
    {Γs : X → Type} {ms : X → Request h d → Test → ℕ+}
    (entries : ∀ x ν j, Γs x → Fin (ms x ν j) → Z)
    (ηs : X → ℝ) (es : X → Request h d → Test → ℝ)
    (D : ∀ x ν j (g : Γs x) (i : Fin (ms x ν j)), Paired (smp x) (ι (entries x ν j g i))
      (smp x).c.fuel.ink w (ηs x) J α (es x ν j) G (M (entries x ν j g i)) → Prop)
    (domain : ∀ᶠ x in F, ∀ β ≤ w.βmax, ∀ z : ℂ,
      ‖z‖ ≤ Real.exp (-w.C * ks x) → z ∈ specDom (ks x ^ β))
    (hD : ∀ᶠ x in F, ∀ ν j g i, ∃ u, D x ν j g i u) :
    ∀ᶠ x in F, ∃ (hs : ∀ β ≤ w.βmax, ∀ z : ℂ,
      ‖z‖ ≤ Real.exp (-w.C * ks x) → z ∈ specDom (ks x ^ β))
      (v : MarkedArray (smp x) ι w (ηs x) J α (es x) G M (entries x)),
      ∀ ν j g i, D x ν j g i (v.paired ν j g i) ∧
        Physical.SamplingData (a := smp x) ((v.issue ha hs).seed ν j g i) (es x ν j) := by
  filter_upwards [domain, hD] with x hs hp
  exact ⟨hs, select (entry := entries x) (ι := ι) (M := M) ha hs
    (fun ν j g i u _ => D x ν j g i u) hp⟩

end MarkedArray
end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
