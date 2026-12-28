import SectionConjecture.LogBound.SeedEstimates.ArrowRank
import SectionConjecture.LogBound.SeedEstimates.OnOpenWindow
import SectionConjecture.LogBound.SeedEstimates.OpenDual
import SectionConjecture.LogBound.SeedEstimates.OpenImage
import SectionConjecture.LogBound.SeedEstimates.OpenSum
import SectionConjecture.LogBound.SeedEstimates.PeriodChange
import SectionConjecture.LogBound.SeedEstimates.PlanCharts

/-!
# The specialized root in the ordered Betti family

Addendum, Proposition `prop:moving` (M3). Choose the entire chart and
numbering before choosing the compact family and its horizontal curves.
Each coefficient evaluation and each marking belongs to the same ordered
plan, including all the inverse images and repeated occurrences.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix MatrixApprox PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push pull std)
open SeedCategory Pivot NodeFrame
open scoped LaurentSeries PowerSeries

variable {R P : Type} [CommRing R] [TopologicalSpace P] {φ : P → R →+* ℂ}

theorem NodeFrame.OnOpen.inverse {A I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [IsDomain R] {F : FlagFamily R I}
    {G : A → P → ℂ → ModuleFlag ℂ I} {ok : A → Set P → Prop}
    (h : OnOpen φ ok F G) (f : Matrix I J R)
    (rank : ∀ {K : Type} [Field K] (ι : R →+* K), Function.Injective ι →
      (f.transpose.map ι).rank = Fintype.card J) :
    OnOpen φ ok (fun K _ σ => (F K σ).comap (castL (f.map σ)))
      (fun a p z => (G a p z).comap (f.map (φ p))) := by
  have e := (h.dual.image f.transpose rank).dual
  simp only [dualF_map, dualF_dualF] at e
  exact e

namespace CircleSeed.GeometricTree

variable [Tangent.Current] {n : FI} {B : P → PointComparison n}
    {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

/-- The numbered input has its prescribed Taylor series on the original base. -/
theorem Input.Chart.presented (s : Input R P) (l : s.Chart) :
    Presented φ (l.Bounds φ) s.flag
      (fun u p z => framed (u p z) l.deg) (RingHom.id R) := by
  refine ⟨⟨l.m, l.order, l.deg, l.T⟩, fun σ => l.flag σ, ?_⟩
  intro W _ _ ψ hp _ u hu
  obtain ⟨ht,r,C,hr,hC,hb⟩ := hu
  refine ⟨u,r,C,hr,hC,hb,?_, fun _ _ _ _ _ => rfl⟩
  intro p hy i j
  rw [show ψ p = φ p from hp p hy]
  exact ht p hy i j

/-- Use the same open for the ordinary Laurent calculation and the analytic
readings. The restriction step is the dual of an image of the transpose. -/
theorem Plan.onOpen [IsDomain R] [Nonempty P] (d : Plan φ n B Y) (l : d.Charts) :
    OnOpen φ (d.covered l) Y (d.horizontal l) := by
  let p := Classical.arbitrary P
  induction d with
  | fuel s =>
    change s.Chart at l
    exact ⟨1, one_ne_zero, (l.presented s (φ := φ)).change (algebraMap R (Localization.Away 1))⟩
  | plus a b ha hb =>
    change a.Charts × b.Charts at l
    exact (ha l.1).plus (hb l.2)
  | map a f agree hs ha =>
    exact (ha l).image f.dr (fun ι hi => f.rank_map p agree hs ι hi)
  | comap a f agree hi ha =>
    exact (ha l).inverse f.dr (fun ι hι => f.rank_comap p agree hi ι hι)

/-- A single graded frame for all marked centres with the given root period
bounds. The punctured family is read in the original Betti order, while its
value at zero is obtained by specializing the entire Laurent flag. -/
theorem Plan.window [IsDomain R] [Nonempty P]
    (d : Plan φ n B Y) (l : d.Charts) :
    ∃ h : R, h ≠ 0 ∧ ∃ (m : ℕ) (e : Fin m ≃ n.α) (w : Fin m → ℤ),
      ∀ (W : Set P), W.Nonempty → IsCompact W →
        (∀ x, ContinuousOn (fun p => φ p x) W) → (∀ p ∈ W, φ p h ≠ 0) →
        ∀ u : d.Curves, d.covered l u W →
        (∃ C : ℝ, ∀ p ∈ W, ∀ i j, ‖(B p).P.val i j‖ ≤ C ∧ ‖(B p).P⁻¹.val i j‖ ≤ C) →
        ∃ (r C : ℝ) (Ψ : P → ℂ → Matrix (Fin m) (Fin m) ℂ),
          0 < r ∧ 0 < C ∧ FrameFamilyBounds W w Ψ r C ∧
          ∀ p ∈ W, Puncture p d (d.read l u p) ∧
            (∀ z : ℂ, z ≠ 0 → ‖z‖ < r →
              d.read l u p z = push (basisMap ℂ e) (push (Ψ p z) (std w))) ∧
            Antitone (Y ℂ (φ p)).sp ∧
            push (B p).P.val (Y ℂ (φ p)).sp =
              push (basisMap ℂ e) (push (Ψ p 0) (std w)) := by
  obtain ⟨x,hx,m,e,w,h⟩ := (d.onOpen l).window
  refine ⟨x,hx,m,e,w,?_⟩
  intro W hw hW hc hn u hu hB
  obtain ⟨r,C,U,hr,_,hb,hg⟩ := h W hw hW hc hn u hu
  obtain ⟨L,Ψ,hL,hΨ,he⟩ := period_change e hb (fun p => (B p).P) hB
  refine ⟨r,L,Ψ,hr,hL,hΨ,?_⟩
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := hg p hp
  refine ⟨d.puncture l u hu p hp, ?_, h₂, ?_⟩
  · intro z hz hl
    rw [d.read_eq, h₁ z hz hl]
    exact he p z
  · rw [h₃]
    exact he p 0

end CircleSeed.GeometricTree
end SectionConjecture.LogBound.SeedEstimates
