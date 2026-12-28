import SectionConjecture.Ported.OAI.FullRoom
import OAI.NumberTheory.Transcendence.IteratedPeriods.DiskDetection

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open HodgeBounds PuiseuxBounds Puiseux

variable {A G K : Type} [CommRing A] [Group G] [CommRing K]
    {C : PuncturedLineData A} {c : A} {e : ℕ+} {F : Torsor C.B G}
    {r : Room c F e}

section Helpers

open Polynomial

/-- An element of a smooth `ℚ`-algebra that vanishes at every complex point is zero. -/
private theorem eq_zero_of_forall_complex {R : Type} [CommRing R] {φ : ℚ →+* R}
    (hφ : φ.Smooth) {a : R} (h : ∀ y : R →+* ℂ, y a = 0) : a = 0 := by
  let := φ.toAlgebra
  have : Algebra.Smooth ℚ R := hφ
  have := isReduced_of_smooth ℚ R
  exact (IteratedPeriods.isNilpotent_of_forall_complexPoint_eq_zero (K := ℚ)
    fun y => h y.toRingHom).eq_zero

/-- The punctured room over a smooth `ℚ`-algebra is smooth over `ℚ`. -/
private theorem smooth_room [Algebra ℚ A] [Algebra.Smooth ℚ A] (r : Room c F e) :
    ((algebraMap r.E r.M).comp (r.rail.comp (algebraMap ℚ A[X]))).Smooth := by
  have : Algebra.Smooth A A[X] := .mk
  have h₁ : (algebraMap ℚ A[X]).Smooth := RingHom.smooth_algebraMap.mpr (.comp ℚ A A[X])
  have h₂ : r.rail.Smooth :=
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).mp r.rail_etale).2
  have := r.away
  exact (h₁.comp h₂).comp (RingHom.Smooth.holdsForLocalizationAway r.M r.peg)

/-- At a cusp the line coordinate is a unit on the punctured room. -/
private theorem isUnit_rail_X (h : c ∈ C.holes) :
    IsUnit (algebraMap r.E r.M (r.rail X)) := by
  have := r.away
  have hn : notch C c = X := by simp [notch, h]
  rw [← hn]
  exact IsLocalization.Away.algebraMap_isUnit r.peg

/-- A complex point of the punctured room `r'` lifts to the full room `r` over a
compatible point of the base of `r`, with the same reading on the frame. -/
private theorem FullRoom.exists_point (full : FullRoom r) {r' : Room c F e}
    (y' : r'.M →+* ℂ) (z : r.D →+* ℂ)
    (hz : ∀ p, z (algebraMap A[X] r.D p) = y' (algebraMap r'.E r'.M (r'.rail p))) :
    ∃ y : r.M →+* ℂ, (∀ d, y (algebraMap r.E r.M (algebraMap r.D r.E d)) = z d) ∧
      ∀ a, y (r.take a) = y' (r'.take a) := by
  obtain ⟨s⟩ := r.full z
  have hs (p : A[X]) : s (r.rail p) = y' (algebraMap r'.E r'.M (r'.rail p)) :=
    (s.commutes (algebraMap A[X] r.D p)).trans (hz p)
  have := r.away
  have := r'.away
  have unit : IsUnit (s.toRingHom r.peg) := by
    change IsUnit (s (r.rail (notch C c)))
    rw [hs]
    exact (IsLocalization.Away.algebraMap_isUnit r'.peg).map y'
  let t : r.M →+* ℂ := IsLocalization.Away.lift r.peg unit
  have ht (x : r.E) : t (algebraMap r.E r.M x) = s x := IsLocalization.Away.lift_eq _ unit x
  have same : (t.comp r.take).comp (algebraMap C.B F) =
      (y'.comp r'.take).comp (algebraMap C.B F) := by
    apply C.hom_ext
    · intro a
      simp only [RingHom.comp_apply]
      rw [r.base, r'.base, ht]
      exact hs (Polynomial.C a)
    · simp only [RingHom.comp_apply]
      rw [r.line, r'.line, ht]
      exact hs _
  let S₁ : Sol ((y'.comp r'.take).comp (algebraMap C.B F)) F :=
    ⟨t.comp r.take, fun b => RingHom.congr_fun same b⟩
  let S₂ : Sol ((y'.comp r'.take).comp (algebraMap C.B F)) F :=
    ⟨y'.comp r'.take, fun _ => rfl⟩
  obtain ⟨g, hg, -⟩ := F.unique _ S₁ S₂
  obtain ⟨σ, η, hσ, hη⟩ := full.deck g
  refine ⟨t.comp η, fun d => ?_, fun a => ?_⟩
  · rw [RingHom.comp_apply, hσ, ht, σ.commutes, s.commutes]
  · rw [RingHom.comp_apply, hη]
    exact DFunLike.congr_fun hg a

/-- `Reads` transports along an isomorphism of punctured rooms over the
identification of their bases. -/
private theorem reads_of_bijective {r' : Room c F e} (reads' : FullRoom.Reads r')
    (ι : r'.D ≃ₐ[A[X]] r.D) (f : r'.M →+* r.M) (hf : Function.Bijective f)
    (hb : ∀ d, f (algebraMap r'.E r'.M (algebraMap r'.D r'.E d)) =
      algebraMap r.E r.M (algebraMap r.D r.E (ι d)))
    (ht : f.comp r'.take = r.take) : FullRoom.Reads r := by
  intro K _ x hu v vb vw
  let φ := RingEquiv.ofBijective f hf
  have key (y : r'.M) : φ.symm (f y) = y := φ.symm_apply_apply y
  have hι (p : A[X]) : (x.comp ι.toRingHom) (algebraMap A[X] r'.D p) =
      x (algebraMap A[X] r.D p) := congrArg x (ι.commutes p)
  obtain ⟨op, hop, hopt⟩ := @reads' K _ (x.comp ι.toRingHom) (by rw [hι]; exact hu) v
    (fun a => (vb a).trans (hι _).symm) (vw.trans (hι _).symm)
  refine ⟨op.comp φ.symm.toRingHom, fun d => ?_, ?_⟩
  · have hd := hb (ι.symm d)
    rw [ι.apply_symm_apply] at hd
    rw [RingHom.comp_apply, ← hd]
    change op (φ.symm (f _)) = x d
    rw [key, hop]
    exact congrArg x (ι.apply_symm_apply d)
  · ext a
    rw [← hopt, ← ht]
    change op (φ.symm (f (r'.take a))) = op (r'.take a)
    rw [key]

end Helpers

/-- The normalized room chosen before the marking lifts every compatible
punctured reading, even when it was chosen using only fullness. -/
theorem FullRoom.reads [RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (full : FullRoom r) (h : c ∈ C.holes) (pitch : Pitch C c G e)
    (gen : ∀ (B : Subring r.M),
      (∀ d : r.D, algebraMap r.E r.M (algebraMap r.D r.E d) ∈ B) →
      (∃ u ∈ B, algebraMap r.E r.M r.peg * u = 1) →
      (∀ f, r.take f ∈ B) → B = ⊤) :
    FullRoom.Reads r := by
  obtain ⟨r', full', reads'⟩ := full_cusp_room_exists h F pitch
  let ι : r'.D ≃ₐ[Polynomial A] r.D :=
    IsLocalization.algEquiv (Submonoid.powers (shade C c e)) r'.D r.D
  let x₀ : r'.D →+* r.M := (algebraMap r.E r.M).comp ((algebraMap r.D r.E).comp ι.toRingHom)
  have hx₀ (p : Polynomial A) :
      x₀ (algebraMap (Polynomial A) r'.D p) = algebraMap r.E r.M (r.rail p) :=
    congrArg (fun t => algebraMap r.E r.M (algebraMap r.D r.E t)) (ι.commutes p)
  obtain ⟨f, hfb, hft⟩ := @reads' r.M _ x₀ (by rw [hx₀]; exact isUnit_rail_X h) r.take
    (fun a => (r.base a).trans (hx₀ _).symm) (r.line.trans (hx₀ _).symm)
  have hfp (p : Polynomial A) :
      f (algebraMap r'.E r'.M (r'.rail p)) = algebraMap r.E r.M (r.rail p) :=
    (hfb _).trans (hx₀ p)
  have surj : Function.Surjective f := by
    refine RingHom.range_eq_top.mp (gen f.range (fun d => RingHom.mem_range.mpr
      ⟨_, (hfb (ι.symm d)).trans ?_⟩) ?_ fun a => RingHom.mem_range.mpr
        ⟨r'.take a, RingHom.congr_fun hft a⟩)
    · exact congrArg (fun t => algebraMap r.E r.M (algebraMap r.D r.E t)) (ι.apply_symm_apply d)
    · have := r'.away
      obtain ⟨u, hu⟩ :=
        (IsLocalization.Away.algebraMap_isUnit (S := r'.M) r'.peg).exists_right_inv
      have hp : f (algebraMap r'.E r'.M r'.peg) = algebraMap r.E r.M r.peg := hfp _
      exact ⟨f u, RingHom.mem_range.mpr ⟨u, rfl⟩, by rw [← hp, ← map_mul, hu, map_one]⟩
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun a ha =>
      eq_zero_of_forall_complex (smooth_room r') fun y' => ?_
    let z : r.D →+* ℂ :=
      y'.comp ((algebraMap r'.E r'.M).comp ((algebraMap r'.D r'.E).comp ι.symm.toRingHom))
    have hz (p : Polynomial A) :
        z (algebraMap (Polynomial A) r.D p) = y' (algebraMap r'.E r'.M (r'.rail p)) :=
      congrArg (fun t => y' (algebraMap r'.E r'.M (algebraMap r'.D r'.E t))) (ι.symm.commutes p)
    obtain ⟨y, hyb, hyt⟩ := full.exists_point y' z hz
    have hy : y.comp f = y' := by
      refine full'.ext _ _ (fun p => ?_) (fun b => ?_)
      · rw [RingHom.comp_apply, hfp]
        exact (hyb _).trans (hz p)
      · rw [RingHom.comp_apply, ← hyt]
        exact congrArg y (RingHom.congr_fun hft b)
    rw [← hy, RingHom.comp_apply, ha, map_zero]
  intro K _ x hu v vb vw
  exact reads_of_bijective reads' ι f ⟨inj, surj⟩ hfb hft x hu v vb vw

end SectionConjecture.LogBound.TraceCharts
