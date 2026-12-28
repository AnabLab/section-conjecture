import OAI.NumberTheory.Transcendence.Geo.An.CP
import OAI.NumberTheory.Transcendence.Lefschetz.Move

/-!
# Local transport on a projective family from corrections of homogeneous vectors

For the single twist in the Fermat pencil, the exterior of the node
includes points at infinity. Use a nonzero coordinate at the point in
question, which need not be the affine coordinate of the pencil.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Filter Topology AlgebraicGeometry AlgebraicGeometry.PSpace
open OAI.NumberTheory.Transcendence Analytic Betti

variable {ι : Type} [Fintype ι] [Nonempty ι]
    (F : ℂ → (ι → ℂ) → ℂ)

/-- The entire family, including the singular fibre. -/
def locus : Set (ℂ × CP ι) :=
  {x | ∀ v : ι → ℂ, Rep x.2 v → F x.1 v = 0}

variable (hF : Continuous (Function.uncurry F))
    (hom : ∀ t v, F t v = 0 → ∀ c : ℂ, F t (c • v) = 0)

include hom in
theorem mem_locus {x : ℂ × CP ι} {v : ι → ℂ} (hv : Rep x.2 v) :
    x ∈ locus F ↔ F x.1 v = 0 := by
  refine ⟨fun h => h v hv, fun h w hw => ?_⟩
  obtain ⟨u, rfl⟩ := hv.exists_unit_smul hw
  rw [Units.smul_def]
  exact hom _ _ h _

include hom hF in
theorem closed_locus : IsClosed (locus F) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro x hx
  obtain ⟨i, hi⟩ := exists_inChart x.2
  have hx' : F x.1 (normVec i x.2) ≠ 0 := fun h => hx ((mem_locus F hom hi.rep).mpr h)
  have hc : ContinuousAt (fun y : ℂ × CP ι => F y.1 (normVec i y.2)) x :=
    hF.continuousAt.comp (f := fun y : ℂ × CP ι => (y.1, normVec i y.2))
      (continuousAt_fst.prodMk
        ((CP.regAt_normVec (k := .hol) hi).continuousAt.comp continuousAt_snd))
  filter_upwards [hc.eventually_ne hx',
    continuousAt_snd.eventually (CP.eventually_inChart hi)] with y hy hyi
  exact fun h => hy ((mem_locus F hom hyi.rep).mp h)

include hom in
/-- It suffices to correct the equation locally on homogeneous vectors,
leaving a solution unchanged. -/
theorem canMove_of_correction (x : locus F) (i : ι)
    (hi : InChart x.val.2 i)
    (c : ℂ × (ι → ℂ) → (ι → ℂ))
    (hc : ∀ᶠ z in 𝓝 (x.val.1, normVec i x.val.2), ContinuousAt c z ∧
      F z.1 (c z) = 0 ∧ (F z.1 z.2 = 0 → c z = z.2)) :
    CanMove (fun y : locus F => y.val.1) ∅ x := by
  classical
  let φ : locus F × ℂ → ℂ × (ι → ℂ) := fun p => (p.2, normVec i p.1.val.2)
  let w : locus F × ℂ → ι → ℂ := fun p => c (φ p)
  have hφ : ∀ p : locus F × ℂ, InChart p.1.val.2 i → ContinuousAt φ p := fun p hp =>
    continuousAt_snd.prodMk ((CP.regAt_normVec (k := .hol) hp).continuousAt.comp
      (f := fun p : locus F × ℂ => p.1.val.2) (by fun_prop : Continuous _).continuousAt)
  have hmem : ∀ p : locus F × ℂ, w p ≠ 0 → F p.2 (w p) = 0 →
      (p.2, CP.proj (w p)) ∈ locus F := fun p hw h =>
    (mem_locus F hom (x := (p.2, CP.proj (w p))) (CP.rep_proj hw)).mpr h
  let g : locus F × ℂ → locus F := fun p =>
    if h : (p.2, CP.proj (w p)) ∈ locus F then ⟨_, h⟩ else x
  let P : locus F × ℂ → Prop := fun p =>
    InChart p.1.val.2 i ∧ (ContinuousAt c (φ p) ∧ F (φ p).1 (c (φ p)) = 0 ∧
      (F (φ p).1 (φ p).2 = 0 → c (φ p) = (φ p).2)) ∧ w p ≠ 0
  set p₀ : locus F × ℂ := (x, x.val.1)
  have hx0 : F x.val.1 (normVec i x.val.2) = 0 := x.property _ hi.rep
  have hφ0 : φ p₀ = (x.val.1, normVec i x.val.2) := rfl
  have hφt : Tendsto φ (𝓝 p₀) (𝓝 (x.val.1, normVec i x.val.2)) := by
    rw [← hφ0]; exact (hφ p₀ hi).tendsto
  have hw0 : w p₀ = normVec i x.val.2 := hc.self_of_nhds.2.2 hx0
  have hcw : ContinuousAt w p₀ := by
    have := hc.self_of_nhds.1
    rw [← hφ0] at this
    exact this.comp (hφ p₀ hi)
  have hw0' : w p₀ ≠ 0 := hw0 ▸ CP.rep_ne_zero hi.rep
  have hP : ∀ᶠ p in 𝓝 p₀, P p := by
    filter_upwards [(by fun_prop : Continuous fun p : locus F × ℂ => p.1.val.2
      ).continuousAt.eventually (CP.eventually_inChart hi),
      hφt.eventually hc, hcw.eventually_ne hw0'] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hgP : ∀ p, P p → (g p).val = (p.2, CP.proj (w p)) := fun p hp => by
    simp only [g, dite_eq_left (hmem p hp.2.2 hp.2.1.2.1)]
  refine CanMove.iff_exists.mpr ⟨g, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hP] with p hp
  have hp' := hp.self_of_nhds
  refine ⟨?_, by rw [hgP p hp'], by simp, fun he => ?_⟩
  · refine (IsInducing.subtypeVal (t := locus F)).continuousAt_iff.mpr ?_
    have hwp : ContinuousAt w p := hp'.2.1.1.comp (hφ p hp'.1)
    refine ContinuousAt.congr (f := fun q => (q.2, CP.proj (w q))) ?_
      (hp.mono fun q hq => (hgP q hq).symm)
    exact continuousAt_snd.prodMk
      ((CP.regAt_proj (k := .hol) hp'.2.2).continuousAt.comp hwp)
  · apply Subtype.ext
    have hF0 : F (φ p).1 (φ p).2 = 0 := by
      change F p.2 (normVec i p.1.val.2) = 0
      rw [he]; exact p.1.property _ hp'.1.rep
    have hwp : w p = normVec i p.1.val.2 := hp'.2.1.2.2 hF0
    rw [hgP p hp', hwp, CP.proj_of_rep hp'.1.rep, he]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing
