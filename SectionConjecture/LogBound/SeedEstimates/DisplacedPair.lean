import SectionConjecture.LogBound.SeedEstimates.WindowReads
import SectionConjecture.LogBound.JointPlan.Centres.SelectedBlocks

/-!
# Paired displaced displays at the actual selected lift

For #2721, trmark 122–161. Read both long blocks of the original nomination with
their respective windows. The two branch records pin down the algebraic starting
points and endpoint characters. They do not identify a Betti continuation among
marks with the same character. That geometric choice must supply the corresponding
`Source` and install the indicated vertex family along the path. The table proof
uses those marked sources directly.

At the receiver the sample-dependent matching acts on the arithmetic lists.
The two complex displays here keep their original common and arc order.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open SectionConjecture.LogBound.JointPlan.Centres
open Filter Topology

variable {R P ι : Type} [CommRing R] [Tangent.Current] [Finite ι]
open MarkedWires

variable {S E k U : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field k] [IsAlgClosed k]
    [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]
    [CommRing U]

/-- U is a common open upstairs mapping to the pulled back cover and to the diagram.
The complex displacement path has its own endpoint. The start has its prescribed lift.
The Betti continuation is an additional geometric input. -/
structure Bare.Branch (D : Bare R P ι) (fromE : E →+* U) (fromR : R →+* U)
    (q : E →+* ℂ) (base : unitInterval → S →+* ℂ) (p : P) where
  path : unitInterval → E →+* ℂ
  continuous : ∀ x, Continuous (fun t => path t x)
  start : path 0 = q
  above : ∀ t, (path t).comp (algebraMap S E) = base t
  endpoint : U →+* ℂ
  finish : endpoint.comp fromE = path 1
  marked : endpoint.comp fromR = D.φ p

/-- The two windows and both tables are indexed by the same chosen diagram.
The base paths in the application are the two actual base arguments of trmark
122–161 pulled back along the displacement interval. The mark includes the chosen
Betti paths. At a receiver use LiftPairing.arcAt_receiver and its inverse on this
same x. Neither receiver permutation is applied to the two complex tables. -/
def Bare.DisplacedPair (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (wb wa : D.Window d) (L : LiftPairing (S := S) E k) (v : ℕ → k →+* ℂ)
    (fromE : E →+* U) (fromR : R →+* U)
    {I X O : FI} {h t r : ℕ} {b : CentralBand}
    (c a : WireSide D.root.n h t r b) (B : Scales.Band) (energy : ℝ)
    (w u : ℕ → ℕ) (T : ∀ l, L.Γ l → Option (LiftMatrices D.root.n I X O h t r))
    (extra : ∀ l, L.Γ l → (z : LiftMatrices D.root.n I X O h t r) →
      z.Nomination c a B energy (w l) (u l) → Type*)
    {H : Ranks.Hodge h t r}
    (pick : ∀ l x z, T l x = some z → L.SelectedCentres c a B energy w u T extra H l x z)
    (x : ∀ l, L.Γ l) (retained : Set ℕ) (ρb ρa : ℕ → P)
    (βb βa : ∀ l (z : LiftMatrices D.root.n I X O h t r),
      z.Nomination c a B energy (w l) (u l) → unitInterval → S →+* ℂ) : Prop :=
  D.Exhibits d → (∀ s ∈ D.inputs, s.seed.OnChart) →
  (∀ l ∈ retained, ∃ (z : LiftMatrices D.root.n I X O h t r) (hz : T l (x l) = some z),
    let q := (pick l (x l) z hz).nomination
    Nonempty (D.Branch fromE fromR (L.commonAt l (v l) (x l)).toRingHom (βb l z q) (ρb l)) ∧
    Nonempty (D.Branch fromE fromR (L.arcAt l (v l) (x l)).toRingHom (βa l z q) (ρa l)) ∧
    wb.Source (ρb l) z.common ∧ wa.Source (ρa l) z.arc) →
  let blocks := fun l => L.selectedBlocks c a B energy w u T extra pick l (x l)
  wb.Reads ρb retained (fun l => (blocks l).1.F) (fun l => (blocks l).1.G) ∧
  wa.Reads ρa retained (fun l => (blocks l).2.F) (fun l => (blocks l).2.G)

/-- Both window comparisons are read at the same selection. -/
theorem Bare.displacedPair (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (wb wa : D.Window d) (L : LiftPairing (S := S) E k) (v : ℕ → k →+* ℂ)
    (fromE : E →+* U) (fromR : R →+* U)
    {I X O : FI} {h t r : ℕ} {b : CentralBand}
    (c a : WireSide D.root.n h t r b) (B : Scales.Band) (energy : ℝ)
    (w u : ℕ → ℕ) (T : ∀ l, L.Γ l → Option (LiftMatrices D.root.n I X O h t r))
    (extra : ∀ l, L.Γ l → (z : LiftMatrices D.root.n I X O h t r) →
      z.Nomination c a B energy (w l) (u l) → Type*)
    {H : Ranks.Hodge h t r}
    (pick : ∀ l x z, T l x = some z → L.SelectedCentres c a B energy w u T extra H l x z)
    (x : ∀ l, L.Γ l) (retained : Set ℕ) (ρb ρa : ℕ → P)
    (βb βa : ∀ l (z : LiftMatrices D.root.n I X O h t r),
      z.Nomination c a B energy (w l) (u l) → unitInterval → S →+* ℂ)
    (hb : wb.SourceGoal) (ha : wa.SourceGoal) :
    D.DisplacedPair d wb wa L v fromE fromR c a B energy w u T extra pick x
      retained ρb ρa βb βa := by
  intro hd hc h
  constructor
  · apply wb.reads hd hc
    intro l hl
    obtain ⟨z, hz, _, _, src, _⟩ := h l hl
    dsimp only
    rw [L.selectedBlocks_at c a B energy w u T extra pick hz]
    exact (hb hd).2.2 _ _ src (pick l (x l) z hz).nomination.common
  · apply wa.reads hd hc
    intro l hl
    obtain ⟨z, hz, _, _, _, src⟩ := h l hl
    dsimp only
    rw [L.selectedBlocks_at c a B energy w u T extra pick hz]
    exact (ha hd).2.2 _ _ src (pick l (x l) z hz).nomination.arc

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
