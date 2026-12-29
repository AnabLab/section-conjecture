import SectionConjecture.LogBound.SeedEstimates.TowerStops
import SectionConjecture.LogBound.SeedEstimates.TensorLevels
import SectionConjecture.LogBound.SeedEstimates.IssuedTable

/-!
# Issuing a wire from the stops at a chosen level

Trmark 155–220. The bottom of the route is fixed before the
visible level and point. Use the full tower of the given frame
both for the deck group and the horizontal coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open SAV OAI.NumberTheory.Transcendence
open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open Vertical AV TorusCharts PeriodBounds HodgeBounds MarkedSystems PuiseuxBounds
open HodgeBounds.FourierGates
open HodgeBounds.CompositeHeights (Airy)
open Transport MarkedCharts TraceCharts RootedSweep HallFrames
open VolumeComparison Puiseux MovingGates Matrix Groups
open scoped Polynomial

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {U₀ : Universal G g} {U : ScalarOpen U₀.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    {H : Centre U N K L} {σ : k →+* ℂ}
    {O : OriginChart G} {r₀ : U₀.family.Normalized O} {ι : Type} {z₀ : ι → O.R}
    {R : Type} [CommRing R] [IsDomain R]
    {f : MvPolynomial (Fin (g + (model G).dim)) k →+* H.ring} {A : RationalChart f}
    {p : H.ring[X] →+* R} {q : R →+* H.ring} (D : MovingChart A p q)
    {z : H.ring →+* ℂ} {hσ : ∀ i : k, z (f (MvPolynomial.C i)) = σ i}
    {C : Cage (D.orderedHall σ z hσ)}
    {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {π : T → (D.orderedHall σ z hσ).Pt} {Y : VariationTuple}
    {V : TensorPresentation Y I} {arm : ∀ j, Pass C.W (Y.U j)}
    {place : Placement C P (fun t => (π t).toRingHom)}
    {n det bound : ℕ} (F : NamedFrame V arm place n det bound)
    {n₀ : ℕ} (level : ℕ) (β : D.R →+* qbar)


/-- All coordinates are in the very ring of the underlying moving chart. -/
structure StopsTable (n₀ : ℕ) where
  adapted : (D.coords C 0 (F.levels n₀)).Adapted
  M : MarkedChart (D.bottom C 0 (F.levels n₀))
  table : TableLevel M C (F.levels level)
  origin : β.comp table.base.toRingHom = M.q
  fixed : ∀ r, table.base r = r
  degree : Nat.card (GL I (ZMod (2 ^ level))) ∣ M.e.val
  axis : table.base ((D.coords C 0 (F.levels n₀)).u 0) = D.ψ Polynomial.X
  horiz : ∀ j : Fin (g + (model G).dim), table.base ((D.coords C 0 (F.levels n₀)).u j.succ) =
    D.ψ (Polynomial.C (A.chart (MvPolynomial.X j)))

/-- No further choice of covers after the level is given. -/
def stops_table (pos : 1 ≤ n₀) (le : n₀ ≤ level) : StopsTable D F level β n₀ :=
  let a := frame_table D C F.cusp F.full pos le β
  let b := a.2.choose_spec.choose_spec
  ⟨a.1, a.2.choose, a.2.choose_spec.choose, b.1, b.2.1, dvd_of_eq b.2.2.1.symm,
    b.2.2.2.1, b.2.2.2.2.1⟩

omit [Nonempty I] in
/-- At the order chosen for a single frame the exact degree is retained. -/
theorem stops_table_degree (pos : 1 ≤ n₀) (le : n₀ ≤ level) :
    (stops_table D F level β pos le).M.e.val = Nat.card (GL I (ZMod (2 ^ level))) :=
  (frame_table D C F.cusp F.full pos le β).2.choose_spec.choose_spec.2.2.1

/-- Keep the actual table of a marked seed. Its order can be shared
with other systems. The cusp and deck already ensure divisibility. -/
def StopsTable.ofLevel (M : MarkedChart (D.bottom C 0 (F.levels n₀)))
    (table : TableLevel M C (F.levels level)) (base : β = M.q)
    (fixed : ∀ r, table.base r = r) : StopsTable D F level β n₀ where
  adapted := D.adapted C 0 _
  M := M
  table := table
  origin := by
    apply RingHom.ext
    intro x
    exact (congrArg β (fixed x)).trans (RingHom.congr_fun base x)
  fixed := fixed
  degree := by
    rw [Nat.card_congr table.deck.toEquiv]
    exact M.pitch F.cusp
  axis := fixed _
  horiz _ := fixed _

variable {D F level β} {aux : C.aux = 1}
    (u : TowerStops σ r₀ z₀ D F n₀ aux) (a : StopsTable D F level β n₀)
    (hr : (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)).Fit a.M)
    (g₀ : Vertex I u.tour.m → a.M.G) (w : MovingGates.Ink (D.coords C 0 (F.levels n₀)).Var)
    (lit : ∀ γ : (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)).Markings
      a.M (D.coords C 0 (F.levels n₀)),
      Lit w (u.X.route (word u.tour.order) (fun _ => Equiv.refl Unit)) γ)
    {A' E : Type} [Fintype A'] [DecidableEq A'] [Fintype E] {d : Axes A'}
    {K₀ : IntermediateField ℚ qbar} (v : Axes.Inputs d K₀ E)
    (f' : Axes.Increments (D.coords C 0 (F.levels n₀)) E)
    (e : A' → ℕ+) (c B : Airy qbar) (l : ℕ) (Z : Option Nat.Primes → Finset A')
    (hf : (v.plug f').Fits (rootOrders a.M (D.coords C 0 (F.levels n₀))) e none w
      ((v.plug f').after E w c B l Z))
    {ℓ : PrescribedBranch ℂ} (τ : qbar →+* ℂ) (hd : a.M.e = ℓ.d)
    (depth : A' → ℝ) (hs : depth d.sigma = ℓ.S true) (hc : depth d.cusp = ℓ.S false)
    (phase : A' → Circle) (jets : ℕ) {K₁ : Region}

set_option maxHeartbeats 400000 in
/-- Use the actual bottom and full level on this traversal. -/
def TowerStops.issue (present : Nonempty H.Fibre) (size : K₁.len ≤ level) :
    TablePoint F (issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
      (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      (fun _ _ => 1) (fun _ _ _ => 1)) :=
  u.tour.at_issue u.X hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    present u.start (map_zero D.toSpread) u.endpt F.cusp a.table size β a.origin
    (a.fixed _) (a.fixed _)

open Specialize Metric

set_option maxHeartbeats 400000 in
/-- The coordinates of the local inverse are measured from the point
of the chosen lift. This can differ from the anchor of the ordered hall. -/
def TowerStops.motion_from (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (θ : Spin) (χ : (Fin (g + (model G).dim) → ℂ) → A.R →+* ℂ)
    {η : ℝ} (hc' : ∀ r, ContinuousOn (fun x => χ x r) (closedBall 0 η))
    (pt : H.ring →+* ℂ)
    (coords : ∀ x ∈ closedBall 0 η, ∀ i,
      χ x (A.chart (MvPolynomial.X i)) = pt (f (MvPolynomial.X i)) + x i)
    {x₀ x₁ : Fin (g + (model G).dim) → ℂ}
    (h₀ : x₀ ∈ closedBall 0 η) (h₁ : x₁ ∈ closedBall 0 η)
    (base : (χ x₀).comp D.ev = τ.comp β)
    (move : ∀ i, x₁ i = x₀ i +
      subPt (v.plug f') τ ((issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
        (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
        (fun _ _ => 1) (fun _ _ _ => 1)).palette θ) (some i.succ)) :
    letI : Algebra A.R[X] (D.orderedHall σ z hσ).A := D.param
    (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      present size).Motion D.ev (χ x₁) :=
  letI : Algebra A.R[X] (D.orderedHall σ z hσ).A := D.param
  { u := θ
    axis := a.axis
    h := fun i => A.chart (MvPolynomial.X i)
    pass := a.horiz
    q := χ
    b₀ := fun i => pt (f (MvPolynomial.X i))
    η := η
    cont := hc'
    coords := coords
    z₀ := x₀
    z₁ := x₁
    zero := h₀
    one := h₁
    start := by
      change ((χ x₀).comp D.ev).comp a.table.base.toRingHom = τ.comp a.M.q
      rw [base]
      exact congrArg τ.comp a.origin
    move := move
    end_eq := rfl }

set_option maxHeartbeats 400000 in
/-- Horizontal motion based at the anchor of the ordered hall. -/
def TowerStops.motion (present : Nonempty H.Fibre) (size : K₁.len ≤ level)
    (θ : Spin) (χ : (Fin (g + (model G).dim) → ℂ) → A.R →+* ℂ)
    {η : ℝ} (hc' : ∀ r, ContinuousOn (fun x => χ x r) (closedBall 0 η))
    (coords : ∀ x ∈ closedBall 0 η, ∀ i,
      χ x (A.chart (MvPolynomial.X i)) = z (f (MvPolynomial.X i)) + x i)
    {x₀ x₁ : Fin (g + (model G).dim) → ℂ}
    (h₀ : x₀ ∈ closedBall 0 η) (h₁ : x₁ ∈ closedBall 0 η)
    (base : (χ x₀).comp D.ev = τ.comp β)
    (move : ∀ i, x₁ i = x₀ i +
      subPt (v.plug f') τ ((issuedWire (L := ⟨FI.of I, K₁⟩) u.X (word u.tour.order) hr g₀
        (issuedLaws a.M) w lit v f' e c B l Z hf τ hd depth hs hc phase jets
        (fun _ _ => 1) (fun _ _ _ => 1)).palette θ) (some i.succ)) :
    letI : Algebra A.R[X] (D.orderedHall σ z hσ).A := D.param
    (u.issue a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
      present size).Motion D.ev (χ x₁) :=
  u.motion_from a hr g₀ w lit v f' e c B l Z hf τ hd depth hs hc phase jets
    present size θ χ hc' z coords h₀ h₁ base move

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet
