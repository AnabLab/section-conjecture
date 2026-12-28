import SectionConjecture.LogBound.ScalarSteps.Scale
import SectionConjecture.LogBound.ScalarSteps.ScaledLeak

/-!
# The marked additive step at the order of the source prices

Apply the normalized budget to both directions at the actual dyadic
Taylor order. The output uses the original signal and keeps the cold
mode explicit for the two endpoint rescalings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open Filter Topology OAI.NumberTheory.Transcendence
open PeriodBounds VolumeComparison PriceBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Leakage
open PadicSchanuel Polylogarithm Polylogarithm.Shape FourierFrames FlagConstruction TorusPaths
open TorusActions TorusCovariance

variable {ι : Type} {w : ThermalScale ι} {s : Shape} {N : ℕ} [NeZero N]
  {c : s.Code} {i : s.Q} {k ρ ε H R t T B ζ τ : ℝ} {C K : ℕ}
  {V : ThermalReg w} {D : ι → ℕ}
  {x : Bool → ι → s.Q → ℂ} {u : Bool → s.Q → ℂ}
  {E : ThermalSystem w}

section Calendar

variable {P n : ℕ}

/-- The physical order may be selected at a later amplitude. It
only has to come from the paired cutoff almost everywhere. -/
theorem Calendar.tuned_of_cutoffs (a : SharedOrders k P) (hk : 2 ≤ k)
    (hp : 0 < ρ) (m : ℕ) (j : ι → ℕ) (hj : Tendsto j w.U atTop)
    (temp : ∀ᶠ l in w.U, w.temp l = tick (j l))
    (amplitude : n ≤ P)
    (order : ∀ᶠ l in w.U, ∃ y : Cutoffs k (Flags.Amplitude.dyadic n) (j l) m,
      D l = 2 ^ y.taylor) :
    Tuned w D (signal k (m + 3) * ρ) (2 * ρ * k ^ 9) := by
  obtain ⟨h, h', band⟩ := Calendar.tuned a hk hp m j hj temp
  refine ⟨h, h', ?_⟩
  filter_upwards [hj.eventually (eventually_ge_atTop a.start), order, band] with l hl ho hD
  obtain ⟨y, hy⟩ := ho
  rw [hy, ← Calendar.agree a amplitude hl y]
  exact hD

end Calendar

/-- Record a horizontal return at scale R. The exceptional measure
is still at most τ even if the replica count is very large. -/
theorem scaled_lift (p : Action s N V) {l : s.Label c i N}
    {a b : s.Q → ℂ} (hl : HasHorizontalDisk τ H K a b l)
    {X Y : StateLimit E V} (f : C(Circle, StateLimit E V))
    (centre : dist (wCenter f) Y ≤ R * τ / 2) (radius : ∀ z, dist (f z) X ≤ R * B)
    (boundary : ∀ z ∈ l.good,
      dist (f z) (run (MatrixIso.perm fun j => p j (l.jump z)) X) ≤ R * τ / 2) :
    (stitch p l).LiftSuccess X Y (R * B) (R * τ / 2) τ := by
  refine ⟨fun z => run (X := StateLimit E) (MatrixIso.perm fun j => p j (l.jump z)) X,
    ⟨hl.bad, f, centre, radius, boundary⟩, fun z _ => ?_⟩
  exact X.lim_rep.run _

variable [∀ j, NeZero (D j)] (p : Action s N V) (r : ∀ b j, Endpoint N (point (x b j)))

/-- Realize a marked source step using the supplied four menus and their return loops
(Addendum Proposition B.1(a) and pojunction 85–143). -/
theorem source_leg_of_menu [E.Kit] {m : ℕ} (hk : 2 ≤ k) (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ z, v z = ‖z‖)
    (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (drift : ∀ a, Tendsto (x a) w.U (𝓝 (u a)))
    (menu : Bool → Bool → Finset (s.Label c i N))
    (tests : ∀ a b, ∀ l ∈ menu a b, HasHorizontalDisk τ H K (u a) (u b) l)
    (fetch : ∀ a b, ∃ B', ∀ᶠ j in w.U, HasLogDisks H B' (menu a b) (x a j) (x b j))
    (hH : 100 ≤ H) (hR : R = signal k (m + 3)) (tune : Tuned w D (R * ρ) H)
    (X : Bool → StateLimit E V) (q : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * t) ≤ R * ρ / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * T) ≤ R * ζ / 2)
    (loops : ∀ a b, ∀ l ∈ menu a b,
      ∃ f : C(Circle, StateLimit E V), dist (wCenter f) (X b) ≤ R * τ / 2 ∧
        (∀ z, dist (f z) (X a) ≤ R * B) ∧ ∀ z ∈ l.good,
          dist (f z) (run (MatrixIso.perm fun j => p j (l.jump z)) (X a)) ≤ R * τ / 2)
    (fee : 3 * 10^6 * (R * ρ) ≤ ε * signal k m) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      (∀ᶠ j in w.U, EqOutside i (x false j) (x true j) ∧
        ∀ A : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) A (r false j) (r true j)) ∧
      dist (run d (StateLimit.cold E (mode w D) ⊠ run (turn p (x false) (r false)) (X false)))
        (StateLimit.cold E (mode w D) ⊠ run (turn p (x true) (r true)) (X true))
        ≤ ε * signal k m := by
  let := CauchyBound.holds
  obtain ⟨d, data, mat⟩ := exists_bidirectional_transport CauchyTransportEstimates.holds
    c i V p D x menu _ _ hH tune (spin_size hH ends drift i) fetch
  refine ⟨change p r d, ?_, (change_dist p r d X).trans_le (le_trans ?_ fee)⟩
  · obtain ⟨_, h⟩ := fetch false true
    filter_upwards [h] with j hj
    exact ⟨hj.along, eval_change p r j (mat j) hv (small_of_tube hv hj.tube_left)
      (small_of_tube hv hj.tube_right) hj.along⟩
  · have pos : 0 < R := hR.symm ▸ signal_pos (by linarith) _
    apply scaled_displacement pos q tune short deep data
    intro a b l hl
    obtain ⟨L, hL, rfl⟩ := (mem_masks ..).mp hl
    obtain ⟨f, hc, hb, he⟩ := loops a b L hL
    exact scaled_lift p (tests a b L hL) f hc hb he

/-- Apply the two budgets from `schedule` to the original marked
source, with the paired physical signal and the unpaired final fee.
Use `Calendar.tuned_of_cutoffs` for the order and `exists_fraction`
for the last scalar inequality. -/
theorem source_leg [E.Kit] {m : ℕ} (hk : 2 ≤ k) (v : AbsoluteValue ℂ ℝ)
    (hv : ∀ z, v z = ‖z‖) (supply : DiskEstimates s C K τ H)
    (order : H ^ K ≤ (N : ℝ)) (code : s.CodeBounds c (H ^ C))
    (ends : ∀ a, s.AdmissibleEndpoint c H (u a))
    (off : ∀ a b, EqOutside i (u a) (u b))
    (drift : ∀ a, Tendsto (x a) w.U (𝓝 (u a)))
    (fixed : ∀ a b, ∀ᶠ j in w.U, EqOutside i (x a j) (x b j))
    (hH : 100 ≤ H) (hR : R = signal k (m + 3)) (tune : Tuned w D (R * ρ) H)
    (X : Bool → StateLimit E V) (q : ErrorBudget ρ t T (B * 2) ζ τ τ)
    (short : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * t) ≤ R * ρ / 2)
    (deep : ∀ a, tailNorm (StateLimit.cold E V) (X a) (R * T) ≤ R * ζ / 2)
    (loops : ∀ a b (l : s.Label c i N), HasHorizontalDisk τ H K (u a) (u b) l →
      ∃ f : C(Circle, StateLimit E V), dist (wCenter f) (X b) ≤ R * τ / 2 ∧
        (∀ z, dist (f z) (X a) ≤ R * B) ∧ ∀ z ∈ l.good,
          dist (f z) (run (MatrixIso.perm fun j => p j (l.jump z)) (X a)) ≤ R * τ / 2)
    (fee : 3 * 10^6 * (R * ρ) ≤ ε * signal k m) :
    ∃ d : JetRegister V D ⇝ JetRegister V D,
      (∀ᶠ j in w.U, EqOutside i (x false j) (x true j) ∧
        ∀ A : Route N i (point (x false j)) (point (x true j)),
          evalGL j d = Route.port (p j) v c (D j) A (r false j) (r true j)) ∧
      dist (run d (StateLimit.cold E (mode w D) ⊠ run (turn p (x false) (r false)) (X false)))
        (StateLimit.cold E (mode w D) ⊠ run (turn p (x true) (r true)) (X true))
        ≤ ε * signal k m := by
  obtain ⟨menu, tests, fetch⟩ := menus supply order code ends off drift fixed
  exact source_leg_of_menu p r hk v hv ends drift menu tests fetch hH hR tune X q short deep
    (fun a b l hl => loops a b l (tests a b l hl)) fee

end

end SectionConjecture.LogBound.ScalarSteps
