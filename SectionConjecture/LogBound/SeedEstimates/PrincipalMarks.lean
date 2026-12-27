import OAI.NumberTheory.Transcendence.GeometricPeriods.GermGeometry.PrincipalCover
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Geo.RET.Removal
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.AlgebraicGeometry.ZilberPink.Availability.EmbeddingReturn

/-!
# Preserving both marks when the ordinary diagram shrinks

In the packet for #2721 the pass has already been chosen by the
ordinary diagram. To reach a given mark we must lift through this
pass itself. On the universal cover the locus where the denominator
does not vanish is connected. Lift a path in that locus and use
uniqueness of lifts to identify its endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open AlgebraicGeometry Set Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Analytic
open OAI.AlgebraicGeometry.ZilberPink.Availability

variable {H J : Hall} {r : J.A}

/-- Local complex coordinates on the mark space are induced from the base. -/
private theorem local_chart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]
    {p : X → Y} (h : IsLocalHomeomorph p) (x : X) :
    letI := Plots.induced p; HolIsoAt p x := by
  obtain ⟨e, hx, rfl⟩ := h x
  let := Plots.induced e
  have he := e.open_target.eventually_mem (e.map_source hx)
  have right : e ∘ e.symm =ᶠ[𝓝 (e x)] id := he.mono fun _ hy => e.right_inv hy
  refine ⟨regAt_induced _ h.continuous, e.symm,
    regAt_induced_of_comp e ?_ (regAt_id.congr right.symm),
    (e.open_source.eventually_mem hx).mono fun _ hy => e.left_inv hy, right⟩
  exact he.mono fun _ hy => e.symm.continuousAt hy

private theorem large_marks (J : Hall) (r : J.A)
    (hne : {s : J.Mark | J.loc s r ≠ 0}.Nonempty) :
    IsConnected {s : J.Mark | J.loc s r ≠ 0} ∧ Dense {s : J.Mark | J.loc s r ≠ 0} := by
  let π := Sp.map (algebraMap J.E J.A)
  have : Smooth π :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let q := (Sol.ptHomeo (algebraMap J.E ℂ) J.A) ∘ J.loc
  let := Plots.induced q
  have iso : ∀ x, HolIsoAt q x := local_chart
    ((Sol.ptHomeo (algebraMap J.E ℂ) J.A).isLocalHomeomorph.comp J.covering.isLocalHomeomorph)
  have : CManifold J.Mark := ⟨fun x => ⟨_, (iso x).hasDim_iff.mpr (π.hasDim_an _)⟩⟩
  have hol := fun x => (iso x).1.subtype_val
  have same : {s : J.Mark | J.loc s r ≠ 0} = {s | (q s).val.support ∈ PrimeSpectrum.basicOpen r} := by
    ext s
    simp only [mem_ofPred_eq, Sp.complex_support_mem, q, Function.comp_apply,
      Sol.ptHomeo_apply_val, Sol.toRingHom_pt, Sol.coe_toRingHom]
  rw [same] at hne ⊢
  have hd := Scheme.pt.dense_hol_preimage hol (PrimeSpectrum.basicOpen r).isOpen hne
  exact ⟨(HolLarge.scheme_preimage hol (PrimeSpectrum.basicOpen r).isOpen hd).connected, hd⟩

private theorem fraction (f : Pass H J) (h : f.Inlet r) (z : H.A) :
    ∃ a b : J.A, ∀ w : H.A →+* ℂ, w (f.ψ b) ≠ 0 ∧ w z = w (f.ψ a) / w (f.ψ b) := by
  let := f.ψ.toAlgebra
  have := h.away
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj r z
  refine ⟨a, r ^ n, fun w => ?_⟩
  have hb := ((h.unit.pow n).map w).ne_zero
  rw [map_pow]
  exact ⟨hb, (eq_div_iff hb).mpr (by rw [← map_mul, show z * f.ψ r ^ n = f.ψ a from ha])⟩

private theorem lift_mark (f : Pass H J) (h : f.Inlet r)
    {x : J.Mark} (hx : J.loc x r ≠ 0) : x ∈ range f.lift := by
  let U := {s : J.Mark | J.loc s r ≠ 0}
  have op : IsOpen U := isOpen_ne_fun ((Sol.continuous_apply r).comp J.loc.continuous)
    continuous_const
  have path := op.isConnected_iff_isPathConnected.mp (large_marks J r ⟨x,hx⟩).1
  have h0 : f.lift H.zero ∈ U := by
    change J.loc (f.lift H.zero) r ≠ 0
    rw [f.loc_lift]
    exact (h.unit.map (H.loc H.zero).toRingHom).ne_zero
  obtain ⟨γ, hγ⟩ := path.joinedIn _ h0 _ hx
  have each (t : unitInterval) : J.loc (γ t) ∈ range f.pt := by
    rw [h.range_pt]
    exact hγ t
  choose u hu using each
  have cu : Continuous u := by
    apply (Sol.continuous_iff _).mpr
    intro z
    obtain ⟨a,b,hs⟩ := fraction f h z
    have val (t : unitInterval) : J.loc (γ t) b ≠ 0 ∧
        u t z = J.loc (γ t) a / J.loc (γ t) b := by
      rw [← hu]
      exact hs (u t).toRingHom
    have c (j : J.A) : Continuous (fun t => J.loc (γ t) j) :=
      (Sol.continuous_apply j).comp (J.loc.continuous.comp γ.continuous)
    exact ((c a).div (c b) fun t => (val t).1).congr fun t => (val t).2.symm
  have u0 : u 0 = H.loc H.zero := by
    have eq : f.pt (u 0) = f.pt (H.loc H.zero) := by rw [hu, γ.source, f.loc_lift]
    ext z
    obtain ⟨a,b,hs⟩ := fraction f h z
    have val (w : H.Pt) : w z = f.pt w a / f.pt w b := (hs w.toRingHom).2
    rw [val (u 0), val (H.loc H.zero), eq]
  obtain ⟨v, hv, v0⟩ := H.covering.exists_path_lifts ⟨u,cu⟩ H.zero u0
  have eq : f.lift ∘ v = γ := by
    refine J.covering.eq_of_comp_eq (f.lift.continuous.comp v.continuous) γ.continuous
      (funext fun t => ?_) 0 ?_
    · change J.loc (f.lift (v t)) = J.loc (γ t)
      rw [f.loc_lift, show H.loc (v t) = u t from congrFun hv t, hu]
    · simp [v0]
  exact ⟨v 1, (congrFun eq 1).trans γ.target⟩

/-- OAI's coverage property for the fixed lift of a principal pass. -/
theorem principal_coverage : GeometricPeriods.GermGeometry.Cove where
  covers {H J} f hf := by
    obtain ⟨r, h⟩ := hf
    have range_eq : range f.lift = J.loc ⁻¹' range f.pt := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨H.loc x, (f.loc_lift x).symm⟩
      · rw [h.range_pt]
        exact fun x hx => lift_mark f h hx
    refine ⟨range_eq, ?_⟩
    change Dense (range f.lift)
    have ne := range_nonempty f.lift
    rw [range_eq, h.range_pt] at ne ⊢
    exact (large_marks J r ne).2

/-- Every choice of lifts of the two endpoints works with the original
embedding. This also permits prescribing both sheets in advance. -/
theorem principal_via (f : Pass H J) (hf : f.Principal) (p : EmbeddingReturn J)
    {x y : H.Mark} (hx : f.lift x = p.x) (hy : f.lift y = p.y) :
    p.φ.comp (H.eval x) = H.eval y := by
  obtain ⟨r, h⟩ := hf
  have on_base (a : J.A) : p.φ (H.eval x (f.ψ a)) = H.eval y (f.ψ a) := by
    change p.φ (f.pt (H.loc x) a) = f.pt (H.loc y) a
    rw [← f.loc_lift, ← f.loc_lift, hx, hy]
    exact p.spec a
  ext z
  obtain ⟨a,b,hs⟩ := fraction f h z
  rw [RingHom.comp_apply, (hs (H.eval x)).2, (hs (H.eval y)).2, map_div₀,
    on_base, on_base]

/-- One chosen home mark works for all embedding returns. Only the
home mark has to be tested against the removed divisor. -/
theorem principal_return (f : Pass H J) (hf : f.Principal) (x : H.Mark)
    (p : EmbeddingReturn J) (hx : f.lift x = p.x) :
    ∃ q : EmbeddingReturn H, q.x = x ∧ q.pass f = p := by
  obtain ⟨r, h⟩ := hf
  have nz : J.loc p.x r ≠ 0 := by
    rw [← hx, f.loc_lift]
    exact (h.unit.map (H.loc x).toRingHom).ne_zero
  have nz' : J.loc p.y r ≠ 0 := by
    rw [← p.spec]
    exact (map_ne_zero p.φ).mpr nz
  obtain ⟨y,hy⟩ := lift_mark f h nz'
  exact ⟨⟨x,y,p.φ,principal_via f h.principal p hx hy⟩,rfl, EmbeddingReturn.ext hx hy rfl⟩

/-- The same upstairs reference point works before choosing the returns.
The condition is exactly nonvanishing at the original point. -/
theorem principal_mark (f : Pass H J) (h : f.Inlet r)
    (s : J.Mark) (hs : J.loc s r ≠ 0) :
    ∃ x : H.Mark, f.lift x = s ∧ ∀ p : EmbeddingReturn J, p.x = s →
      ∃ q : EmbeddingReturn H, q.x = x ∧ q.pass f = p := by
  obtain ⟨x,hx⟩ := lift_mark f h hs
  exact ⟨x,hx,fun p hp => principal_return f h.principal x p (hx.trans hp.symm)⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
