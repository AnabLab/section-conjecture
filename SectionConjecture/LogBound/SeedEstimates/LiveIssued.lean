import SectionConjecture.LogBound.SeedCategory.HomeOn
import OAI.AlgebraicGeometry.ZilberPink.Availability.CertifiedArcs
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.DeligneEstimate
import SectionConjecture.LogBound.SeedEstimates.LandingSource
import SectionConjecture.LogBound.SeedEstimates.IssuedOn
import SectionConjecture.LogBound.SeedEstimates.MeasuredWeights
import SectionConjecture.LogBound.SeedEstimates.ShiftedPage
import SectionConjecture.LogBound.SeedEstimates.StrictGauge

/-!
# The joint measurement at a nominated landing

The prescribed fuel choices give both the weights at the reference
pick and the measured flags at the displaced point. The source window
and the ordinary degree data are retained for subsequent restrictions.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Matrix HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Transport Period Nonstandard Grid PadCalculus OrdinaryTree SeedCategory FlagRealization
open FlagInterpolation hiding ht Maps
open Wire Wire.Register ValuedLattice Schanuel Circuit MarkedWires Arena DigitWindows LeafSeat
open CircleSeed M5 Active ScalarCopy.Labels JointPlan.DiskCentre ArchSlice
open Presentation CAT VolumeComparison Seating SeedCompilation Adapter LimitStates
open JointPlan.ProbeProducts JointPlan.Centres Transport.PeriodCalibration
open JointPlan.Centres.WireSide Active.Stage Requests
open scoped LaurentSeries Alphabet Grid

universe z v v'

variable {K : IntermediateField ℚ ℂ} {Z : SystemData} [Tangent.Current]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}

set_option maxHeartbeats 400000 in
/-- One chart test, one cap and one live table at all retained centres. -/
theorem LivePlan.issued (s : LivePlan (admissible d B.selection) E)
    {ι : Type} [Finite ι] (π : MvPolynomial ι ℚ →+* E.1.A) (onto : Function.Surjective π)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (iE : d ≤ E)
    (T : Set E.1.A) (fin : T.Finite)
    (flag : RationalFlags)
    (basis : GL s.root.n.α ℤ) (b₁ : GL s.root.n.α ℂ)
    (eq : basis.val.map (Int.castRingHom ℂ) = b₁.val) (wt : s.root.n.α → ℤ)
    (adapt : s.root.weight.map (basis.val.map (Int.castRingHom ℚ)) = std (-wt)) :
    let f := j.comp (Desk.arrow (show d.1 ≤ E.1 from iE))
    ∃ (cap mref : ℕ) (r : Z.X.H.A) (x : E.1.A), mref ≤ cap ∧ f.Inlet r ∧ HomeOn Z r ∧ x ≠ 0 ∧
      ∃ (N₀ m₀ : ℕ) (e : Fin m₀ ≃ s.root.n.α) (degrees : Fin m₀ → ℤ),
      ∀ W : Set E.1.Mark, W.Nonempty → IsCompact W → (∀ t ∈ W, E.1.eval t x ≠ 0) →
      ∃ win : (s.table π onto).Window s.plan, (∃ hm : win.m = m₀,
        win.order = (finCongr hm).trans e ∧ win.deg = degrees ∘ finCongr hm) ∧
        win.W = {v | v.y ∈ W} ∧ win.b = b₁ ∧ win.N = N₀ ∧ win.Specializes ∧ win.SourceGoal ∧
        LivePlan.IssuedOn.{z,v,v'} (B := B) (Z := Z) s W win wt cap mref f r T := by
  let _ : HodgeMetric.Rules := HodgeMetric.rules
  have disc := Availability.certifyArcs HodgeMetric.settled
  intro f
  obtain ⟨l, r, x, hx, N₀, m₀, e, degrees, landing⟩ :=
    LivePlan.landing_source.{z,v} (B := B) s π onto b₁
  obtain ⟨mref, inlet, hin, reference⟩ := evaluation_after_shrinking.{z,v} (B := B)
    s.plan s.allowed s.still good share hj iE (s.table π onto) (fun _ => rfl) T fin
  let q := requests.{z,v} (B := B) s.plan s.allowed
  let cap := max (max (Finset.univ.sup fun x => (q x).exponent) mref) (s.plan.fuelBound r)
  have homeOn : HomeOn Z inlet := home_on Z good (by
    intro h
    have u := hin.unit.ne_zero
    exact u (by rw [h, map_zero]))
  refine ⟨cap, mref, inlet, x, (le_max_right ..).trans (le_max_left ..), hin, homeOn, hx,
    N₀, m₀, e, degrees, ?_⟩
  intro W hW compact reg
  obtain ⟨u, radius, pos, _, est, per, matchU, win, order, window, hb, hN, spec, src, read⟩ :=
    landing W hW compact reg
  refine ⟨win, order, window, hb, hN, spec, src, ?_⟩
  have read' : ∀ p ∈ win.W, ∀ z : ℂ, z ≠ 0 → ‖z‖ < win.r →
      s.plan.read l u p z = push (MatrixApprox.basisMap ℂ win.order)
        (push (win.Ψ p z) (std win.deg)) := fun p hp z hz hr => by
    rw [read p hp z hz hr, (win.shows p hp z hz hr).eq]
  have basis_eq : basis.val.map (Int.castRingHom ℂ) = win.b.val := by rw [hb, eq]
  unfold LivePlan.IssuedOn
  intro p req ρ retained I X O h t r₀ M₀ raw source P b len room disp A R ℓ w pick O₀ marks C' ε κ
    Pt hε hκ band seats land g
  have weights := Requests.reference_weights.{z,v} (B := B) flag s.plan s.allowed
  have spins := Requests.window_spins.{z,v,v'} (B := B) s.plan s.allowed ℓ w b len pick marks
    l u W compact pos matchU r est per mref basis win.b basis_eq
  have page := M5.stage_shifted win l u ρ retained raw (fun i x => (seats x).page i) b len
    marks g ℓ C' ε κ Pt basis basis_eq wt adapt spec read' source P hε hκ
  have strict := s.plan.strict_gauge s.root.weight s.strict
  dsimp only at weights spins page
  eventually M =>
  intro _ _ _ _ _ finJ a ha
  obtain ⟨x₀, lift, stage⟩ := ‡reference a ha
  refine ⟨x₀, lift, ?_⟩
  intro S v₀ run
  have ok := run.good
  have : Giant S.k := ok.giant
  obtain ⟨mark, ψ, home, returns, here, there, entries, issue⟩ := stage run
  refine ⟨mark, ψ, home, returns, here, there, entries, ?_⟩
  intro measured low
  obtain ⟨jump, ref, issued, evs⟩ := issue measured low
  refine ⟨jump, ref, issued, evs, ?_⟩
  obtain ⟨I₀, _, _, _, X₀, L, D, ev, node, arrows, _, _, fixed, _, costs⟩ := evs
  let input := fun x j => PairRequest.Reference.atReference.{z,v} (ref x j)
  have big : ∀ β ∈ Set.Icc S.b₀ S.b₁, Huge (S.k ^ β) :=
    fun _ h => ok.k.rpow_of_st (ok.beta_pos h)
  intro C y hy
  have mem : ∀ c, ☆(⬡(y c) ∈ {v : EmbeddingReturn E.1 | v.y ∈ W}) := by
    intro c
    have h := hy c
    transfer +merge [h]
    exact h
  obtain ⟨H, grades, placed⟩ := ‡spins ev y ref node arrows fixed costs big mem hy
  intro pk paid c
  have leaf := ‡weights input ok (‡disc S ok) (pk c) (paid c)
  obtain ⟨e₀, he₀, matched⟩ := ‡strict ev (pk c) arrows (by rw [node]; exact leaf)
  intro i hi nominated a₀ β m hβ beta height sheet sample cusp depth warm common j₀ hj₀
    reset ω display k b₀ j B₀ F₀ G₀ a mirror sound hF hG hw twist hc deep target
  have width := (‡diskCap_width).symm
  have huge : Huge ☆((ℓ i).S true) := sample.symm ▸ big β beta
  have le : ☆((ℓ i).S true) ≤ S.k := by
    have lt := (ok.beta beta).lt_of_st_lt Limited.one (by simpa using ok.beta_lt beta)
    rw [sample]
    exact (RealAPI.rpow_le_rpow_of_exponent_le ok.k.one_le lt.le).trans_eq
      (RealAPI.rpow_one S.k)
  have sub : BoundLE (Poly S.k) (Subpower (sExp ☆((ℓ i).S true))) := by
    rw [sample]
    exact (show OrientationData S.k β ☆(O₀ i) a₀ from ⟨m,hβ⟩).jump.lift
  have scale : Holds (Poly S.k) S.k := ⟨1, by
    change |S.k| ≤ S.k ^ 1
    rw [pow_one, abs_of_nonneg ok.k.nonneg]⟩
  let _ : Fintype (ScalarCopy.Labels.columns (s.table π onto).root.n).E := finJ
  refine ‡page i hi (y c) (H c) (D (pk c)) nominated (grades c) m hβ width height j₀ e₀ hj₀
    he₀ matched (p := Poly S.k) reset ω display ?_ a mirror sound hF hG hw BoundLE.costPoly
    twist warm hc disp (BoundLE.subpower.trans BoundLE.poly) scale huge le sub deep target
  intro F H₀ block active fwd rev markers gauge
  exact placed pk paid cap le_rfl room c i m hβ width beta height sheet sample cusp
    ok.C depth warm common j₀ e₀ hj₀ he₀ F H₀ reset block _ sub active fwd rev markers gauge

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
