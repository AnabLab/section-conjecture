import SectionConjecture.Ported.OAI.FullRoom
import SectionConjecture.LogBound.TraceCharts.VertexMarking

/-!
# Distinguishing and transporting vertex markings

Trmark 189–220. Recover a central sheet by its constant coefficient at
ordinary vertices and by passage to the punctured chart at a cusp.
A deck map transports the formal solution through the central point by
étale uniqueness. Passage to the vertex commutes with this transport.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.EndpointBase

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison MarkedCharts
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} {r : Room S.c M.F M.e}

/-- The marking on the actual arc determines the central sheet of a room
generated on its punctured part by the base and the level. -/
theorem constantCoeff_eq_of_vertexMarking
    (full : FullRoom r)
    {δ δ' : r.E →+* MvPowerSeries U.Var qbar}
    (hδ : δ.comp r.rail = Polynomial.eval₂RingHom
      ((MvPowerSeries.rename (R := qbar) some).toRingHom.comp (U.taylor M.q))
      (MvPowerSeries.X none))
    (hδ' : δ'.comp r.rail = Polynomial.eval₂RingHom
      ((MvPowerSeries.rename (R := qbar) some).toRingHom.comp (U.taylor M.q))
      (MvPowerSeries.X none))
    (h : vertexMarking (M := M) (U := U) ⟨r, δ, hδ⟩ =
      vertexMarking (M := M) (U := U) ⟨r, δ', hδ'⟩) (b : r.E) :
    MvPowerSeries.constantCoeff (δ b) = MvPowerSeries.constantCoeff (δ' b) := by
  let L₁ : M.RoomLift U := ⟨r, δ, hδ⟩
  let L₂ : M.RoomLift U := ⟨r, δ', hδ'⟩
  have hr (p) : δ (r.rail p) = δ' (r.rail p) := RingHom.congr_fun (hδ.trans hδ'.symm) p
  have hv (f : M.F.A) (i : U.Var → ℤ) (hi : S.c ∈ S.C.holes ∨ i none = 0) :
      (L₁.pass (r.take f)).coeff i = (L₂.pass (r.take f)).coeff i := by
    have e : (vertexMarking L₁ f).coeff i = (vertexMarking L₂ f).coeff i :=
      congrArg (fun t : Puiseux U.Var qbar => t.coeff i) (RingHom.congr_fun h f)
    rw [coeff_vertexMarking, coeff_vertexMarking, ite_eq_left hi, ite_eq_left hi] at e
    exact e
  by_cases hc : S.c ∈ S.C.holes
  · have hp : L₁.pass = L₂.pass := by
      refine full.ext L₁.pass L₂.pass (fun p => ?_) (fun f => ?_)
      · exact (L₁.pass_algebraMap _).trans ((congrArg (sew U.Var qbar) (hr p)).trans
          (L₂.pass_algebraMap _).symm)
      exact HahnSeries.ext (funext fun i => hv f i (Or.inl hc))
    apply congrArg MvPowerSeries.constantCoeff
    exact sew_injective ((L₁.pass_algebraMap b).symm.trans
      ((RingHom.congr_fun hp (algebraMap r.E r.M b)).trans (L₂.pass_algebraMap b)))
  have hp : r.peg = 1 := by simp [Room.peg, notch, hc]
  have extend (z : r.E →+* MvPowerSeries U.Var qbar) :
      ∃ t : r.M →+* qbar, ∀ a, t (algebraMap r.E r.M a) = MvPowerSeries.constantCoeff (z a) := by
    have := r.away
    let g : r.E →+* qbar := MvPowerSeries.constantCoeff.comp z
    have hu : IsUnit (g r.peg) := by rw [hp, map_one]; exact isUnit_one
    exact ⟨IsLocalization.Away.lift _ hu, fun a => IsLocalization.Away.lift_eq _ hu a⟩
  obtain ⟨x, hx⟩ := extend δ
  obtain ⟨y, hy⟩ := extend δ'
  have he : x = y := by
    refine full.ext x y (fun p => ?_) (fun f => ?_)
    · rw [hx, hy, hr]
    obtain ⟨a, n, ha⟩ := r.clear (r.take f)
    rw [hp, map_one, one_pow, mul_one] at ha
    have e := hv f 0 (Or.inr rfl)
    rw [ha] at e ⊢
    rw [hx, hy]
    erw [L₁.pass_algebraMap, L₂.pass_algebraMap, coeff_zero_sew, coeff_zero_sew] at e
    exact e
  rw [← hx, ← hy, he]

/-- A prescribed central point can be recovered from its vertex marking. -/
theorem eq_of_vertexMarking_liftThrough
    (full : FullRoom r)
    {x y : r.E →+* qbar} (hx : r.Over M.q x) (hy : r.Over M.q y)
    (h : vertexMarking (RoomEndpoint.liftThrough M U r x hx) =
      vertexMarking (RoomEndpoint.liftThrough M U r y hy)) :
    x = y := by
  refine RingHom.ext fun b => ?_
  rw [← RoomEndpoint.constantCoeff_liftThrough M U r x hx b,
    ← RoomEndpoint.constantCoeff_liftThrough M U r y hy b]
  exact constantCoeff_eq_of_vertexMarking (M := M) (U := U) (r := r) full
    (RoomEndpoint.liftThrough M U r x hx).lift (RoomEndpoint.liftThrough M U r y hy).lift h b

open MvPowerSeries

variable (M U)

private theorem lift_eq_comp (r : Room S.c M.F M.e)
    (δ δ' : r.E →+* MvPowerSeries U.Var qbar)
    (h : δ'.comp r.rail = δ.comp r.rail) (σ : r.E →ₐ[r.D] r.E)
    (hc : ∀ x, constantCoeff (δ' x) = constantCoeff (δ (σ x))) :
    δ' = δ.comp σ.toRingHom := by
  let _ := r.rail.toAlgebra
  have : Algebra.Etale (Polynomial S.A) r.E := r.rail_etale
  let _ : LinearOrder U.Var := LinearOrder.lift' (Fintype.equivFin U.Var) (Equiv.injective _)
  let I : Ideal (MvPowerSeries U.Var qbar) := Ideal.span (Set.range X)
  have hI : ⨅ i, I ^ i = ⊥ := by
    simpa using (inferInstance : IsHausdorff I (MvPowerSeries U.Var qbar)).iInf_pow_smul
  refine PadicMatch.ext_of_formallyUnramified (R₀ := Polynomial S.A) I hI ?_ ?_
  · have hs : σ.toRingHom.comp r.rail = r.rail :=
      RingHom.ext fun p => σ.commutes (algebraMap (Polynomial S.A) r.D p)
    change δ'.comp r.rail = (δ.comp σ.toRingHom).comp r.rail
    rw [RingHom.comp_assoc, hs, h]
  · intro x
    rw [PowerSeriesIdeal.mk_eq_iff]
    exact hc x

/-- The deck action on the central point induces the same action on the
actual marking, both at ordinary vertices and at the cusp. -/
theorem vertexMarking_push (r : Room S.c M.F M.e)
    (δ δ' : r.E →+* MvPowerSeries U.Var qbar)
    (h : δ.comp r.rail =
      Polynomial.eval₂RingHom ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none))
    (h' : δ'.comp r.rail =
      Polynomial.eval₂RingHom ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none))
    (g : M.G) (σ : r.E →ₐ[r.D] r.E) (η : r.M →+* r.M)
    (he : ∀ x, η (algebraMap r.E r.M x) = algebraMap r.E r.M (σ x))
    (ht : ∀ a : M.F.A, η (r.take a) = r.take (M.F.act g⁻¹ a))
    (hc : ∀ x, constantCoeff (δ' x) = constantCoeff (δ (σ x))) :
    vertexMarking (M := M) (U := U) ⟨r, δ', h'⟩ =
      M.F.push g (vertexMarking (M := M) (U := U) ⟨r, δ, h⟩) := by
  let L : M.RoomLift U := ⟨r, δ, h⟩
  let L' : M.RoomLift U := ⟨r, δ', h'⟩
  have hd := lift_eq_comp M U r δ δ' (h'.trans h.symm) σ hc
  have hp : L'.pass = L.pass.comp η := by
    have := r.away
    apply IsLocalization.ringHom_ext (Submonoid.powers r.peg)
    refine RingHom.ext fun x => ?_
    change L'.pass (algebraMap r.E r.M x) = L.pass (η (algebraMap r.E r.M x))
    rw [he]
    exact (L'.pass_algebraMap x).trans ((congrArg (sew U.Var qbar)
      (RingHom.congr_fun hd x)).trans (L.pass_algebraMap (σ x)).symm)
  have hm (f : M.F.A) : L'.marking f = L.marking (M.F.act g⁻¹ f) := by
    change L'.pass (r.take f) = L.pass (r.take (M.F.act g⁻¹ f))
    rw [hp, RingHom.comp_apply, ht]
  refine RingHom.ext fun f => HahnSeries.ext (funext fun i => ?_)
  change (vertexMarking L' f).coeff i = (vertexMarking L (M.F.act g⁻¹ f)).coeff i
  rw [coeff_vertexMarking, coeff_vertexMarking, hm]

end SectionConjecture.LogBound.TraceCharts.EndpointBase
