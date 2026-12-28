import SectionConjecture.LogBound.SeedEstimates.IssuedVisits
import SectionConjecture.LogBound.SeedEstimates.Rendered
import SectionConjecture.LogBound.TateSeeds.ShiftedTate

/-!
# Read both sectors of the issued scalar trip

Trcal 114–189, 275–312. The position and the grades can be
chosen after the event on the grid. Restrict that event to the
original compact set and keep the actual markings of the scalar
pages in the path comparison.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter Topology
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric MarkedCharts
open LimitStates Schanuel.MovingFlags HodgeState Transport.PeriodCalibration
open scoped Grid Alphabet UpperHalfPlane

variable [OriginalSpaceLaws] [Arena.Facts] {α : Type} {k : α → ℝ}
    {a : ∀ i, ThermalData (k i)} {U : Ultrafilter α} {grows : Tendsto k U atTop}
    {N : ℕ} {t : Therm} {W : Square (HodgeState.sequence a grows).B t}
    {B : Type} [Fintype B] {ι : B → Type}
    [∀ b, DecidableEq (ι b)] [∀ b, Fintype (ι b)]
    {Tag : B → Type} [∀ b, Finite (Tag b)]
    {T : (Σ b, Tag b) → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)}
    {β : ∀ j, MarkedBlock (P j) (ι j.1)}
    {E : ∀ j, ArchChart (β j)}

local notation "span" => Transport.TensorBand.span

open MumfordTate.Spec BoundaryCosts.Physical

/-- Read each arithmetic point of the scalar circuit through the same
change of frame that conjugates the corresponding shear. -/
abbrev TateVisits {b : TensorBand} {k : ℝ} {a : ThermalData k}
    (w : CuspRoute Unit) (x : Fin (w.r.n + 1) → w.M.F.A →+* ℂ)
    (ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i))
    (shear : ∀ l i, Fin (w.r.n + 1) → Equiv.Perm (b.area l i))
    (s : Equiv.Perm b.X) (g : GridW a t) (v : Smooth b.n) (D ε : ℝ) (L : ℕ) :=
  w.Shifted (b := b) x ρ shear s g v.B v.F D ε L

section Home

variable (b : TensorBand) [d : DecidableEq b.n] [f : Fintype b.n]

omit [OriginalSpaceLaws] [Arena.Facts] in
private theorem tate_home {k : ℝ} {a : ThermalData k} (g : GridW a t)
    {Q : Pool} {o : Extras} {j : ℕ} (path : CuspPath.Family Q o j b)
    {σ : qbar →+* ℂ} {scale : Bool → ℝ} (θ : Spin)
    (w : CuspRoute Unit)
    (ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i))
    (shear : ∀ l i, Fin (w.r.n + 1) → Equiv.Perm (b.area l i))
    (issued : ∀ l i, (path l i).toCuspRoute = w.labels (ρ l i) (shear l i))
    (hw : ∀ l f, Absolute σ (Q.tint scale θ ∘ cuspSlot) (w.fibre l f))
    {s : Equiv.Perm b.X} {D δ η : ℝ} {L : ℕ}
    (v : Smooth b.n)
    (visits : TateVisits (b := b) w (evalMarkings σ _ hw) ρ shear s g
      (inBand b v) D (δ*η) L) :
    ∃ route : CircuitPath a.c.fuel η t D (δ*η) L
        (home g v b.R) (witness b g),
      ∀ n, ∀ᶠ (i : ℕ) in a.c.pod.b.U,
        CuspPath.signal path σ scale θ (span n) i (TensorBand.tone k η n i) =
          (render s (fun rev => route.legs.play rev n i)).val := by
  cases Subsingleton.elim b.I.dec d
  cases Subsingleton.elim b.I.fin f
  obtain ⟨c, hc⟩ := visits.m.realize
  refine ⟨(visits.trip.tour hc).circuit σ η, fun n => ?_⟩
  filter_upwards [visits.atIssued hc n] with i hi
  refine Eq.trans ?_ ((visits.trip.tour hc).render_issued s n i _ _ _ _ σ η hi).symm
  let m := TensorBand.tone k η n i
  change evalM σ (Q.tint scale θ ∘ cuspSlot) ((path (span n) i).toCuspRoute.seed m).val = _
  rw [issued]
  exact evalM_gate σ _ (ρ (span n) i) m (w.C * m) (shear (span n) i) hw

end Home

/-- Apply the endpoint bounds and the sampled comparison of the period
trip on a single grid. The scalar path can be any convergent path of
the chart with the displayed sample labels at every replica count. -/
theorem shifted_traversals (grid : GridBounds (HodgeState.sequence a grows).K N W)
    (punctured : ∀ j, (P j).Punctured) (plays : ∀ j, (E j).Plays N)
    {s : ∀ j, Set (T j)} (hs : ∀ j, IsCompact (s j))
    {n : ℕ} {J H : ℝ} (hH : wireBound ι n J ≤ H) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in U,
      let a₀ := a i
      let g : GridW a₀ t := Vec.line W i 0
      ∀ {R : B → ℕ → Type} (p : Plan R n), p.Fits (k i) →
      ∀ (v : Marks ι R) (z : B × Fin n) (θ : Spin),
        let x := selected p v z θ
        Located E s H (k i) z.1 x →
        let b := band ι p z
        let y := inBand b x
        ∀ {Q : Pool} {o : Extras} {d : ℕ} (path : CuspPath.Family Q o d b)
          {σ : qbar →+* ℂ} {scale : Bool → ℝ}
          (w : CuspRoute Unit)
          (ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i))
          (shear : ∀ l i, Fin (w.r.n + 1) → Equiv.Perm (b.area l i)),
          (∀ l i, (path l i).toCuspRoute = w.labels (ρ l i) (shear l i)) →
          ∀ (hw : ∀ l f, Absolute σ (Q.tint scale θ ∘ cuspSlot) (w.fibre l f))
            {D δ η : ℝ} {L : ℕ},
          TateVisits (b := b) w (evalMarkings σ _ hw) ρ shear
            (labels x (p.bin z).r).toEquiv g y D (δ*η) L →
          Nonempty (Rendered (p := p) g v r η L D δ z (CuspPath.signal path σ scale) θ) := by
  choose u hu bound using fun j => grid_endpoints grid (punctured j) (plays j) (hs j) H
  filter_upwards [eventually_all.mpr (fun j => bound j r hr)] with i hi
  intro a₀ g R p hp v z θ x loc b y Q o d path σ scale w ρ shear issued hw D δ η L visits
  obtain ⟨l, pt, hit, had, hB, hF⟩ := loc
  have hk : 1 ≤ k i := one_le_two.trans (a i).c.large
  have hK := (wireWidth (ι := ι) (J := J) hk hp z).trans
    (mul_le_mul_of_nonneg_right hH (Real.log_nonneg hk))
  obtain ⟨lo, up⟩ := hi ⟨z.1, l⟩ (p.bin z).r hK pt
    (subset_of_mem_nhdsSet (hu ⟨z.1, l⟩) hit) had x hB hF
  obtain ⟨q, hq⟩ := tate_home b (d := inferInstanceAs (DecidableEq (ι z.1)))
    (f := inferInstanceAs (Fintype (ι z.1))) g path θ w ρ shear issued hw x visits
  exact ⟨⟨lo, up, q, hq⟩⟩

end
end SectionConjecture.LogBound.SeedEstimates.ArchSlice
