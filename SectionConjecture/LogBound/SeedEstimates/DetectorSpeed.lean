import SectionConjecture.LogBound.SeedCategory.DetectorPair
import SectionConjecture.LogBound.SeedEstimates.TateGraphs
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.ResidueFlow
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.Rescaling
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.FieldTheory.IsAlgClosed.Classification

/-!
# Ordinary speed on the paired rays

For trperiod 1129–1155, #2721 and #3672. Each slope may be chosen on its
own principal open over the original detector. Both arms use its one
adapted gauge. The moving arm translates by the same residue appearing
in the ordinary Tate columns.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open HodgeMetric Transport Period GrowthBounds
open OAI.NumberTheory.Transcendence.Schanuel.Osculation (logLine)
open scoped LaurentSeries PowerSeries

variable [Tangent.Current] {X : SystemData} {n : FI} {Y : HodgeEstimate n}
  {H : Hall} (w : DetectorData X Y) (f : Pass H X.X.H)
  {K : Type} [Field K] [CharZero K] (ψ : H.A →+* K)

/-- The common gauge at the centre of both arms. -/
def centreFlag : ModuleFlag K n :=
  framed (Y.g.map (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ)))) Y.e

variable {w f} {c : H.A} (r : Ray w f w.u c) (σ : K →+* ℂ) (s : H.Mark)

open Cardinal in
omit [Tangent.Current] [CharZero K] in
private theorem embedLaurent (E : IntermediateField ℚ ℂ) [FiniteDimensional ℚ E]
    (g : E →+* K) (σ : K →+* ℂ) :
    ∃ τ : K⸨X⸩ →+* ℂ, ∀ e, τ (algebraMap K K⸨X⸩ (g e)) = algebraMap E ℂ e := by
  let ι : K⸨X⸩ → ℤ → ℂ := fun x i => σ (x.coeff i)
  have inj : Function.Injective ι := by
    intro u v e
    exact HahnSeries.coeff_injective (funext fun i => σ.injective (congrFun e i))
  have b : #(K⸨X⸩) ≤ #ℂ := by
    refine (mk_le_of_injective inj).trans ?_
    rw [mk_arrow, mk_complex, mk_int, lift_id, lift_id, continuum_power_aleph0]
  let := ((algebraMap K K⸨X⸩).comp g).toAlgebra
  have : FaithfulSMul E K⸨X⸩ := (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  obtain ⟨u, hu⟩ := exists_isTranscendenceBasis E K⸨X⸩
  obtain ⟨v, hv⟩ := exists_isTranscendenceBasis E ℂ
  have h : ℵ₀ < #ℂ := mk_complex.symm ▸ aleph0_lt_continuum
  obtain ⟨τ⟩ : Nonempty (K⸨X⸩ →ₐ[E] ℂ) := by
    apply Fields.algHom_trdeg
    rw [lift_id, lift_id, ← hu.cardinalMk_eq_trdeg, ← hv.cardinalMk_eq_trdeg,
      ← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hv mk_le_aleph0 h]
    exact (mk_subtype_le _).trans b
  exact ⟨τ.toRingHom, τ.commutes⟩

omit [CharZero K] in
private theorem idleUnit (reg : r.Regular) :
    IsUnit (Y.g.map (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ)))) := by
  let G := Y.g.map (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ)))
  change IsUnit G
  rw [← mapCenter_castA G]
  exact (reg K ψ).2.unit.map PowerSeries.constantCoeff.mapMatrix

omit [CharZero K] in
private theorem paint (reg : r.Regular) (ad : Y.V.Adapts Y.g Y.e)
    (hs : σ.comp ψ = H.eval s) :
    (centreFlag w f ψ).vecScale σ = (Tate.boundary Y (w.j.comp f)).panelFlag s := by
  let z := (w.j.comp f).lift s
  let A := Y.g.map (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ)))
  have u : IsUnit (A.map σ) := (idleUnit ψ r reg).map σ.mapMatrix
  have e : A.map σ = Y.g.map (Y.B.base.pt (Y.B.D.loc z)) := by
    ext i j
    change _ = Y.B.D.eval ((w.j.comp f).lift s) (Y.B.base.ψ (Y.g i j))
    rw [Pass.eval_lift, ← hs]
    rfl
  rw [centreFlag, ModuleFlag.scale_frame]
  change framed (A.map σ) Y.e = _
  rw [e] at u ⊢
  funext p
  change _ = glSub (Y.c.P z)⁻¹ ((Y.c.fiber z).F p)
  rw [Y.c.F, ad _ u, glSub_inv, OrderIso.eq_symm_apply, glSub_eq_map]
  rfl

/- Use the same embedding for the formal point and its centre. The
restriction of this embedding to K may differ from σ. The speed laws
are stated at every complex point of the base. -/
omit [CharZero K] in
include σ in
private theorem speedData (reg : r.Regular) (ad : Y.V.Adapts Y.g Y.e)
    (v : Speed w.u Y.V) (one : ∀ x, Y.B.face.coord (w.j.pt x) w.u = 1) :
    let D := (pulledResidue (w.j.comp f) Y.V).map ψ
    let A := (Y.V.ω (some w.u)).map ((PowerSeries.map ψ).comp (r.line.comp Y.B.base.ψ))
    (1 + PowerSeries.C (ψ c) * PowerSeries.X) • A = castA D ∧
    framed ((r.active K ψ).G.map (algebraMap _ K⸨X⸩)) Y.e =
      (centreFlag w f ψ).vecScale (algebraMap K K⸨X⸩) := by
  obtain ⟨τ, hτ⟩ := embedLaurent H.E (ψ.comp (algebraMap H.E H.A)) σ
  let q := algebraMap K⟦X⟧ K⸨X⸩
  let ρ := τ.comp q
  let x : H.Pt := ⟨(τ.comp (algebraMap K K⸨X⸩)).comp ψ, hτ⟩
  have const (a : H.A) : ρ (PowerSeries.C (ψ a)) = x a := by
    change τ (q (algebraMap K K⟦X⟧ (ψ a))) = τ (algebraMap K K⸨X⸩ (ψ a))
    rw [IsScalarTower.algebraMap_apply K K⟦X⟧ K⸨X⸩]
  let y := w.j.pt (f.pt x)
  let z : Y.B.D.Pt :=
    ⟨ρ.comp ((PowerSeries.map ψ).comp r.line), fun e => by
      simp only [RingHom.comp_apply, r.constants, PowerSeries.map_C, const]
      exact y.commutes e⟩
  have eq (i : Y.ι) (hi : i ≠ w.u) : Y.B.face.coord z i = Y.B.face.coord y i := by
    change ρ ((PowerSeries.map ψ) (r.line (Y.B.face.X i))) = _
    rw [r.fixed i hi, PowerSeries.map_C, const]
    rfl
  have u : Y.B.face.coord z w.u =
      ρ (1 + PowerSeries.C (ψ c) * PowerSeries.X) := by
    have o : x (f.ψ (w.j.ψ (Y.B.face.X w.u))) = 1 := one (f.pt x)
    change ρ ((PowerSeries.map ψ) (r.line (Y.B.face.X w.u))) = _
    rw [r.along, _root_.map_add, _root_.map_mul, PowerSeries.map_X, PowerSeries.map_C,
      PowerSeries.map_C, mul_comm, _root_.map_add, const, o, _root_.map_add, _root_.map_one]
  obtain ⟨a,b⟩ := v.static z y eq
  dsimp only
  constructor
  · have e := (v.conn z).trans b
    rw [u] at e
    ext i j : 1
    apply (τ.injective.comp (IsFractionRing.injective K⟦X⟧ K⸨X⸩))
    change ρ (_ * _) = ρ (PowerSeries.C (ψ _))
    rw [_root_.map_mul, const]
    exact congrFun (congrFun e i) j
  · have hz : IsUnit (Y.g.map (Y.B.base.pt z)) :=
      (reg K ψ).1.unit.map ρ.mapMatrix
    have hy : IsUnit (Y.g.map (Y.B.base.pt y)) :=
      (idleUnit ψ r reg).map (τ.comp (algebraMap K K⸨X⸩)).mapMatrix
    rw [ad _ hz, ad _ hy] at a
    apply ModuleFlag.scale_injective τ
    rw [centreFlag, ModuleFlag.scale_frame, ModuleFlag.scale_frame, ModuleFlag.scale_frame]
    exact a

open OAI.NumberTheory.Transcendence.Schanuel.Osculation (constant_logLine)

/-- Ordinary speed along the prescribed line, prior to taking the graph. -/
theorem Ray.speedArm {m d k : ℕ} {x : X.X.H.Mark}
    (h : w.SatisfiesBounds m d k x) (reg : r.Regular) (hs : σ.comp ψ = H.eval s) :
    let F := centreFlag w f ψ
    let L := F.vecScale (algebraMap K K⸨X⸩)
    let C := (pulledResidue (w.j.comp f) Y.V).map ψ
    F.vecScale σ = (Tate.boundary Y (w.j.comp f)).panelFlag s ∧
    (idle w f K ψ).F = L ∧
    (r.active K ψ).F =
      L.map (IsNilpotent.exp ((logLine (ψ c) : K⸨X⸩) • castL C)) := by
  let := w.dec
  have ad := h.boundedGauge.adapts
  refine ⟨paint ψ r σ s reg ad hs, (idle w f K ψ).idle rfl
    (g := Y.g.map (ψ.comp (f.ψ.comp (w.j.ψ.comp Y.B.base.ψ)))) rfl, ?_⟩
  obtain ⟨e,frame⟩ := speedData ψ r σ reg ad h.boundedDetector.finds.speed
    h.boundedDetector.one
  let C := (pulledResidue (w.j.comp f) Y.V).map ψ
  obtain ⟨p,hp⟩ := Y.c.nil
  have nil : IsNilpotent C := ⟨p, (Tate.power_zero_iff Y (w.j.comp f) ψ p).mpr hp⟩
  have eq : (r.active K ψ).ω =
      PowerSeries.derivative (R := K) (logLine (ψ c)) • castA C := by
    have u : IsUnit (1 + PowerSeries.C (ψ c) * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp
    rw [logLine, OAI.NumberTheory.Transcendence.Curves.FormalHol.derivative_prim]
    unfold C
    rw [← e, smul_smul, mul_assoc, Ring.inverse_mul_cancel _ u, mul_one]
    rfl
  change framed ((r.active K ψ).M.map (algebraMap _ K⸨X⸩)) Y.e = _
  rw [FormalTransport.M, Matrix.map_mul, FormalTransport.framed_mul, frame,
    (r.active K ψ).exp_P C nil (logLine (ψ c)) (constant_logLine _) eq]

/-- On any open carrying the chosen slope, pull the paired Laurent
flag back by the very same columns as the ordinary log-panel injection. -/
theorem Ray.speedGraph {m d k p : ℕ} {x : X.X.H.Mark}
    (h : w.SatisfiesBounds m d k x) (reg : r.Regular) (hs : σ.comp ψ = H.eval s)
    (nz : Y.c.N ^ (p+1) ≠ 0) (z : Y.c.N ^ (p+1+1) = 0) :
    ((r.active K ψ).F.tensor (dualF (idle w f K ψ).F)).comap
      (castL ((Tate.columns (pulledResidue (w.j.comp f) Y.V) p).map ψ)) =
      (ModuleFlag.graph (logLine (ψ c))).shift (-(p+1)) := by
  obtain ⟨paint,constant,active⟩ := Ray.speedArm ψ r σ s h reg hs
  rw [active, constant]
  exact Tate.shifted Y (w.j.comp f) ψ σ s (centreFlag w f ψ) p hs paint nz z _

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Detector
