import SectionConjecture.LogBound.SeedEstimates.CuspLine
import SectionConjecture.LogBound.TraceCharts.EtaleLift
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Generator

/-!
# One window for the paths on the ordered line

On a compact family of centres, keep one compact set of horizontal
inputs and avoid all nonzero punctures by one positive margin.
Choose the branches on a whole disk before taking any roots.
The argument for the compact family follows MovingChart.compact_lifts,
with an extra open condition on the radius and evaluation.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CuspLine

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Polynomial Filter Topology TraceCharts.EtaleLift
open scoped unitInterval Classical

variable {J : Hall} {R : Type} [CommRing R] [Algebra R[X] J.A] [Algebra.Etale R[X] J.A]
    (ev : J.A →+* R) (hev : ev.comp (algebraMap R[X] J.A) = evalRingHom 0)
    {κ : Type} [Fintype κ] (x : (κ → ℂ) → R →+* ℂ) (Z : Set (κ → ℂ))
    (hc : IsCompact Z) (hx : ∀ z ∈ Z, ∀ᶠ w in 𝓝 z, ∀ r, AnalyticAt ℂ (fun z => x z r) w)

include hev hc hx in
/-- Uniform lift into a prescribed neighbourhood of the central section.
The extra real coordinate allows the clearance bound to vary with the
same small parameter that controls the horizontal displacement. -/
theorem lifts_into (U : Set (ℝ × (J.A →+* ℂ))) (hu : IsOpen U)
    (hU : ∀ z ∈ Z, (0, (x z).comp ev) ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, ∃ a : ℂ → J.A →+* ℂ, a 0 = (x z).comp ev ∧
      ∀ s : ℂ, ‖s‖ ≤ δ → (δ,a s) ∈ U ∧
        (∀ t, a s (algebraMap R[X] J.A t) = eval₂ (x z) s t) ∧
        ∀ r, AnalyticAt ℂ (fun u => a u r) s := by
  let P (δ : ℝ) (z : κ → ℂ) := ∃ a : ℂ → J.A →+* ℂ, a 0 = (x z).comp ev ∧
    ∀ s : ℂ, ‖s‖ ≤ δ → (δ,a s) ∈ U ∧
      (∀ t, a s (algebraMap R[X] J.A t) = eval₂ (x z) s t) ∧
      ∀ r, AnalyticAt ℂ (fun u => a u r) s
  have small : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ Z, P δ z := by
    apply hc.eventually_forall_of_forall_eventually
    intro z hz
    obtain ⟨a, ha, h0, _⟩ := exists_movingLift ev hev (hx z hz)
    have hprod : Continuous (fun w : ℂ × (κ → ℂ) => extend w.2 w.1) := by
      refine continuous_pi fun o => ?_
      cases o <;> simp [extend] <;> fun_prop
    have ac : ContinuousAt a (extend z 0) := by
      have hi : IsInducing (fun h : J.A →+* ℂ => (h : J.A → ℂ)) := ⟨rfl⟩
      apply hi.continuousAt_iff.mpr
      apply continuousAt_pi.mpr
      exact fun r => (ha.self_of_nhds.2 r).continuousAt
    have hparam : Continuous (fun p : ℂ × ℝ × (κ → ℂ) => extend p.2.2 p.1) :=
      hprod.comp (continuous_fst.prodMk continuous_snd.snd)
    have hlim := hparam.tendsto (0,0,z)
    have inU : ∀ᶠ p : ℂ × ℝ × (κ → ℂ) in 𝓝 (0,0,z),
        (p.2.1,a (extend p.2.2 p.1)) ∈ U := by
      have hmap : ContinuousAt (fun p : ℂ × ℝ × (κ → ℂ) => (p.2.1,a (extend p.2.2 p.1))) (0,0,z) :=
        (continuous_snd.fst.continuousAt).prodMk_nhds
          (Filter.Tendsto.comp ac hlim)
      exact hmap (hu.mem_nhds (by simpa only [h0.self_of_nhds] using hU z hz))
    have hall := hlim.eventually ha
    have hp := inU.and hall
    rw [nhds_prod_eq] at hp
    obtain ⟨U₀, hU₀, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hp
    obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hU₀
    have he : ∀ᶠ w : ℝ × (κ → ℂ) in 𝓝 (0, z), w.1 < ε :=
      (continuous_fst.tendsto _).eventually (gt_mem_nhds hε)
    filter_upwards [he, hV, (continuous_snd.tendsto ((0 : ℝ), z)).eventually h0]
      with w hw hv ho
    refine ⟨fun s => a (extend w.2 s), ho, fun s hs => ?_⟩
    have hsU : s ∈ U₀ := hεU (by rw [Metric.mem_closedBall, dist_zero_right]; exact hs.trans hw.le)
    have hs' := hUV (show (s, w) ∈ U₀ ×ˢ V from ⟨hsU, hv⟩)
    refine ⟨hs'.1, hs'.2.1, fun t => (hs'.2.2 t).comp (f := extend w.2) ?_⟩
    apply analyticAt_pi_iff.mpr
    intro i
    cases i <;> simp [extend] <;> first | exact analyticAt_const | exact analyticAt_id
  obtain ⟨δ, hδ, h⟩ := ((eventually_mem_nhdsWithin.and
    (small.filter_mono nhdsWithin_le_nhds)) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Set.Ioi 0 ∧
      ∀ z ∈ Z, P δ z).exists
  exact ⟨δ,hδ,h⟩

variable (C : Cage J) (cusp : C.cusp) {L : Type} [Finite L] (b : L → J.A)

include hev hc hx cusp in
/-- A compact set of inputs in any given open, with one small radius
for both the analytic branch and the nonzero holes. -/
theorem window {G : Set (L → ℂ)} (go : IsOpen G)
    (good : ∀ z ∈ Z, (x z).comp ev ∘ b ∈ G) :
    ∃ K : Set (L → ℂ), IsCompact K ∧ K ⊆ G ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z ∈ Z, ∃ a : ℂ → J.A →+* ℂ, a 0 = (x z).comp ev ∧
        ∀ s : ℂ, ‖s‖ ≤ δ → a s ∘ b ∈ K ∧ (∀ i ∈ C.holes, i ≠ 0 → δ < ‖a s i‖) ∧
          (∀ t, a s (algebraMap R[X] J.A t) = eval₂ (x z) s t) ∧
          ∀ r, AnalyticAt ℂ (fun u => a u r) s := by
  have ct : ContinuousOn (fun z => (x z).comp ev ∘ b) Z := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_pi.mpr fun i => ((hx z hz).self_of_nhds (ev (b i))).continuousAt
  obtain ⟨K,hK,ki,kg⟩ := exists_compact_between (hc.image_of_continuousOn ct)
    go (Set.image_subset_iff.mpr good)
  let U : Set (ℝ × (J.A →+* ℂ)) := {q | q.2 ∘ b ∈ interior K ∧
    ∀ i ∈ C.holes, i ≠ 0 → q.1 < ‖q.2 i‖}
  have op : IsOpen U := by
    have eval (i : J.A) : Continuous (fun q : ℝ × (J.A →+* ℂ) => q.2 i) :=
      continuous_points.mp continuous_snd i
    have op₀ : IsOpen {q : ℝ × (J.A →+* ℂ) | q.2 ∘ b ∈ interior K} :=
      isOpen_interior.preimage (continuous_pi fun i => eval (b i))
    have op₁ : IsOpen {q : ℝ × (J.A →+* ℂ) | ∀ i ∈ C.holes, i ≠ 0 → q.1 < ‖q.2 i‖} := by
      simp only [Set.ofPred_forall]
      apply isOpen_biInter_finset
      exact fun i _ => isOpen_iInter_of_finite (fun _ => isOpen_lt continuous_fst (eval i).norm)
    exact op₀.inter op₁
  have starts : ∀ z ∈ Z, (0,(x z).comp ev) ∈ U := by
    intro z hz
    refine ⟨ki ⟨z,hz,rfl⟩, fun i hi ne => norm_pos_iff.mpr ?_⟩
    have u := C.sep i hi 0 cusp ne
    rw [sub_zero] at u
    exact (u.map ((x z).comp ev)).ne_zero
  obtain ⟨δ,hδ,h⟩ := lifts_into ev hev x Z hc hx U op starts
  refine ⟨K,hK,kg,δ,hδ,fun z hz => ?_⟩
  obtain ⟨a,h0,ha⟩ := h z hz
  refine ⟨a,h0,fun s hs => ?_⟩
  obtain ⟨⟨inK,apart⟩,eval,an⟩ := ha s hs
  exact ⟨interior_subset inK,apart,eval,an⟩

/-- A horizontal lift chosen on the full disk, before fixing either
the angle or the order of a root. Its values are used only on the disk. -/
structure DiskLift (χ : R →+* ℂ) (K : Set (L → ℂ)) (δ : ℝ) where
  a : ℂ → J.A →+* ℂ
  zero : a 0 = χ.comp ev
  mem : ∀ u : ℂ, ‖u‖ ≤ δ → a u ∘ b ∈ K
  apart : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ i ∈ C.holes, i ≠ 0 → δ < ‖a u i‖
  coord : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ t, a u (algebraMap R[X] J.A t) = eval₂ χ u t
  an : ∀ u : ℂ, ‖u‖ ≤ δ → ∀ r, AnalyticAt ℂ (fun s => a s r) u

variable (O : VariationTuple) (e : ∀ j, Option (O.t j).ι → L)

include hev hc hx cusp in
/-- One compact set of horizontal inputs for all the arms of the
formula. The lift at a given centre works for all the powers of the
cusp coordinate and for both the stationary and moving paths. -/
theorem window_for_arms
    (good : ∀ z ∈ Z, ∀ j, (fun i => x z (ev (b (e j (some i))))) ∈ (O.B j).face.good) :
    ∃ K : Set (L → ℂ), IsCompact K ∧
      (∀ v ∈ K, ∀ j, (fun i => v (e j (some i))) ∈ (O.B j).face.good) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Z, Nonempty (DiskLift ev C b (x z) K δ) := by
  let G : Set (L → ℂ) := {v | ∀ j, (fun i => v (e j (some i))) ∈ (O.B j).face.good}
  have op : IsOpen G := by
    unfold G
    simp only [Set.ofPred_forall]
    apply isOpen_iInter_of_finite
    intro j
    exact (O.B j).face.isOpen_good.preimage
      (continuous_pi (fun i => continuous_apply (e j (some i))))
  obtain ⟨K, hk, sub, δ, hδ, lifts⟩ := window ev hev x Z hc hx C cusp b op good
  refine ⟨K, hk, fun _ hv => sub hv, δ, hδ, fun z hz => ?_⟩
  obtain ⟨a, h0, h⟩ := lifts z hz
  exact ⟨a, h0, fun u hu => (h u hu).1, fun u hu => (h u hu).2.1,
    fun u hu => (h u hu).2.2.1, fun u hu => (h u hu).2.2.2⟩

namespace DiskLift

omit [Algebra.Etale R[X] J.A] [Finite L]

variable {ev C b} {χ : R →+* ℂ} {K : Set (L → ℂ)} {δ : ℝ}
    (D : DiskLift ev C b χ K δ) {s τ : ℂ}

private theorem small {u : ℂ} (hu : ‖u‖ ≤ δ) (t : I) : ‖(t : ℝ) * u‖ ≤ δ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hu

/-- Follow the chosen branch along the horizontal ray. -/
def along (s : ℂ) (t : I) := D.a ((t : ℝ) * s)

theorem along_zero (s : ℂ) : D.along s 0 = χ.comp ev := by
  simp [along, D.zero]

theorem along_continuous (hs : ‖s‖ ≤ δ) : Continuous (D.along s) := by
  apply continuous_points.mpr
  intro r
  have h : Continuous fun t : I => (t : ℝ) * s := by fun_prop
  exact continuous_iff_continuousAt.mpr fun t =>
    ((D.an _ (small hs t) r).continuousAt).comp (f := fun x : I => (x : ℝ) * s) (h.continuousAt (x := t))

theorem clear (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ) : Clear C (D.along s) τ :=
  fun t i hi ne => ne_of_apply_ne norm ((small hτ t).trans_lt (D.apart _ (small hs t) i hi ne)).ne

variable (hc : C.cusp) (d : ℕ+) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ)

/-- Both paths are on the same rooted edge. For the stationary path
take s = 0 and the logarithm of the reference point. -/
def path (hc : C.cusp) (d : ℕ+) (hs : ‖s‖ ≤ δ) (hτ : ‖Puiseux.q τ‖ ≤ δ) :
    (rooted C hc d).RootDiagram :=
  cap C hc d (D.along_continuous hs) (D.clear hs hτ)

theorem path_start : (D.path hc d hs hτ).x = χ.comp ev :=
  D.along_zero s

theorem path_base (t : I) (r : J.A) :
    (D.path hc d hs hτ).ray.point t (passive C hc d r) = D.a ((t : ℝ) * s) r :=
  cap_base C hc d _ _ t r

theorem path_end (r : J.A) :
    (D.path hc d hs hτ).u ((rooted C hc d).loc (passive C hc d r)) = D.a s r := by
  rw [path, cap_end]
  simp [along]

theorem path_coord (t : I) (p : R[X]) :
    (D.path hc d hs hτ).ray.point t (passive C hc d (algebraMap R[X] J.A p)) =
      eval₂ χ ((t : ℝ) * s) p := by
  rw [path_base, D.coord _ (small hs t)]

/-- Fixing the ground field at the zero section fixes it over the
entire path, since this field is finite over the rationals. -/
theorem path_field (hχ : (χ.comp ev).comp (algebraMap J.E J.A) = algebraMap J.E ℂ) (t : I) :
    ((D.path hc d hs hτ).ray.point t).comp ((passive C hc d).comp (algebraMap J.E J.A)) =
      algebraMap J.E ℂ := by
  ext r
  rw [RingHom.comp_apply, RingHom.comp_apply, path_base, ← hχ, ← D.along_zero s,
    RingHom.comp_apply]
  let f (t : I) := D.along s t (algebraMap J.E J.A r)
  have fin : (Set.range f).Finite := by
    refine (Set.finite_range (fun g : J.E →ₐ[ℚ] ℂ => g r)).subset ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨((D.along s u).comp (algebraMap J.E J.A)).toRatAlgHom, rfl⟩
  have h : IsPreconnected (Set.range f) := isPreconnected_range
    (continuous_points.mp (D.along_continuous hs) _)
  by_contra ne
  exact h.infinite_of_nontrivial ⟨_, Set.mem_range_self t, _, Set.mem_range_self 0, ne⟩ fin

theorem path_mem (t : I) :
    (D.path hc d hs hτ).ray.point t ∘ passive C hc d ∘ b ∈ K := by
  have eq : (D.path hc d hs hτ).ray.point t ∘ passive C hc d ∘ b = D.a ((t : ℝ) * s) ∘ b :=
    funext fun i => D.path_base hc d hs hτ t (b i)
  rw [eq]
  exact D.mem _ (small hs t)

/-- Read the original affine sections, before the perturbation in
the cusp variable. One and the same evaluation handles every arm. -/
theorem path_line (φ : ℂ →+* ℂ) (base slope : ∀ j, (O.t j).ι → R)
    (hb : ∀ j i, b (e j (some i)) = algebraMap R[X] J.A
      (Polynomial.C (base j i) + X * Polynomial.C (slope j i)))
    (hbase : ∀ j i, χ (base j i) = φ ((O.a j).b i))
    (hslope : ∀ j i, χ (slope j i) = φ ((O.a j).slope i)) (j) (t : I) (i) :
    (D.path hc d hs hτ).ray.point t (passive C hc d (b (e j (some i)))) =
      (O.a j).line φ s t i := by
  rw [hb, path_coord, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, hbase, hslope]
  rfl

end DiskLift

end SectionConjecture.LogBound.SeedEstimates.CuspLine
