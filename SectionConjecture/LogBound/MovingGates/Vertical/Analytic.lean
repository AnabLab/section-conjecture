import SectionConjecture.LogBound.MovingGates.Vertical.Gate
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic

/-!
# Analytic sections for the moving endpoint

The inverse-disk comparison in `trcal.tex` 289–312 and [M] 8121–8227
uses local markings with the base and the interior endpoints fixed. See
`blueprint/Proof-SeedSquare.md`, §4.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open Analytic PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink.Transport Exterior MarkedCharts Filter
open scoped Topology Matrix.Norms.L2Operator

variable {S : Bottom}

/-- The marking lies over the fixed specialization `a` at line coordinate `c + w`.
Here `w` is the displacement measured from the reference coordinate `c`. -/
def fibreLit (P : MarkedChart S) (a : S.A →+* ℂ) (c w : ℂ) (y : P.F.A →+* ℂ) : Prop :=
  y.comp (Jet.origin S.C P.F) = a ∧ y (Jet.coord S.C P.F) = c + w

/-- An analytic displacement that avoids the punctures lifts to a local analytic
marking of the finite étale level. This gives local sections for the inverse-disk
comparison of `trcal.tex` 289–312 and [M] 8121–8227. -/
theorem exists_analytic_fibreLit (P : MarkedChart S) (a : S.A →+* ℂ) (c : ℂ)
    {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hfree : ∀ i ∈ S.C.holes, c + f z ≠ a i) :
    ∃ y : ℂ → P.F.A →+* ℂ, ∀ᶠ t in 𝓝 z,
      fibreLit P a c (f t) (y t) ∧ ∀ r, AnalyticAt ℂ (fun u => y u r) t := by
  classical
  let good (t : ℂ) := ∀ i ∈ S.C.holes, c + f t ≠ a i
  have hline : AnalyticAt ℂ (fun t => c + f t) z := analyticAt_const.add hf
  have hg : ∀ᶠ t in 𝓝 z, good t :=
    (eventually_all_finset _).mpr fun i hi => hline.continuousAt.eventually_ne (hfree i hi)
  let u (t : ℂ) : S.C.B →+* ℂ :=
    if h : good t then S.C.ptHom a (c + f t) (fun i hi => (sub_ne_zero.mpr (h i hi)).isUnit)
    else S.C.ptHom a (c + f z) (fun i hi => (sub_ne_zero.mpr (hfree i hi)).isUnit)
  have hu_base (t : ℂ) (ht : good t) (r : S.A) : u t (algebraMap S.A S.C.B r) = a r := by
    simp [u, ht]
  have hu_line (t : ℂ) (ht : good t) : u t S.C.w = c + f t := by
    simp [u, ht]
  have hu : HolAt (fun t => (u t : S.C.B → ℂ)) z := by
    apply regAt_pi'.mpr
    filter_upwards [hline.eventually_analyticAt, hg.eventually_nhds] with t ht htgood
    intro r
    apply S.C.regAt_family u _ _ r
    · intro b
      exact (holAt_iff.mpr analyticAt_const).congr (htgood.mono fun v hv => (hu_base v hv b).symm)
    · exact (holAt_iff.mpr ht).congr (htgood.mono fun v hv => (hu_line v hv).symm)
  obtain ⟨x⟩ := P.F.nonempty (u z)
  have hx : x.toRingHom.comp (algebraMap S.C.B P.F.A) = u z := RingHom.ext x.commutes
  let g := Sp.map (algebraMap S.C.B P.F.A)
  have : Etale g := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  have hxpt : g.pt (Sp.pt x.toRingHom) = Sp.pt (u z) := by
    change (Sp.map (algebraMap S.C.B P.F.A)).pt (Sp.pt x.toRingHom) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, hx]
  obtain ⟨s, hs, -, hr⟩ := (g.holIsoAt_pt (Sp.pt x.toRingHom)).exists_inverse
  rw [hxpt] at hs hr
  have hupt : HolAt (fun t => Sp.pt (u t)) z := Sp.regAt_pt_iff.mpr hu
  let y (t : ℂ) : P.F.A →+* ℂ := (s (Sp.pt (u t))).toRingHom
  have hsection : HolAt (fun t => s (Sp.pt (u t))) z :=
    hs.fun_comp (f := fun t => Sp.pt (u t)) hupt
  have hy : HolAt (fun t => (y t : P.F.A → ℂ)) z := Sp.regAt_point_iff.mp hsection
  have hcomp : ∀ᶠ t in 𝓝 z, (y t).comp (algebraMap S.C.B P.F.A) = u t := by
    filter_upwards [hupt.continuousAt.tendsto.eventually hr] with t ht
    have he := congrArg (fun p : (Sp S.C.B).pt ℂ => p.toRingHom) ht
    simpa [Function.comp_def, g, Sp.map_pt, Sp.toRingHom_pt, y] using he
  refine ⟨y, ?_⟩
  filter_upwards [hg, hy.eventually, hcomp] with t ht hya hyt
  refine ⟨⟨RingHom.ext fun r => ?_, ?_⟩, fun r => (hya.apply r).analyticAt⟩
  · exact (DFunLike.congr_fun hyt (algebraMap S.A S.C.B r)).trans (hu_base t ht r)
  · exact (DFunLike.congr_fun hyt S.C.w).trans (hu_line t ht)

private theorem analyticAt_matrix {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ℂ → Matrix ι ι ℂ} {z : ℂ} (hf : ∀ i j, AnalyticAt ℂ (fun t => f t i j) z) :
    AnalyticAt ℂ f z := by
  have he : f = fun t => ∑ i : ι, ∑ j : ι, f t i j • Matrix.single i j (1 : ℂ) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (f t)]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [he]
  exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
    (hf i j).fun_smul analyticAt_const

variable {P : MarkedChart S} {M E : Type}
  [Fintype M] [Fintype E] [DecidableEq M] [DecidableEq E]
  (σ : qbar →+* ℂ) (ρ : P.G → Equiv.Perm (M × E)) (D m : ℕ)

private theorem analyticAt_step {p q : ℂ → P.F.A →+* ℂ} {z : ℂ}
    (hp : ∀ r, AnalyticAt ℂ (fun t => p t r) z)
    (hq : ∀ r, AnalyticAt ℂ (fun t => q t r) z) :
    AnalyticAt ℂ (fun t => step σ ρ D m (p t) (q t)) z := by
  let K := analyticAtSubalgebra z
  let C := (algebraMap ℂ K).comp σ
  let pp : P.F.A →+* K := (RingHom.pi p).codRestrict K.toSubring hp
  let qq : P.F.A →+* K := (RingHom.pi q).codRestrict K.toSubring hq
  let ev (t : ℂ) : K →+* ℂ := (Pi.evalRingHom _ t).comp K.val.toRingHom
  let A := step C ρ D m pp qq
  have he (t : ℂ) : A.map (ev t) = step σ ρ D m (p t) (q t) := by
    rw [show A = step C ρ D m pp qq from rfl, step_map]
    rfl
  apply analyticAt_matrix
  intro i j
  have he' : (fun t => step σ ρ D m (p t) (q t) i j) = (A i j).val :=
    funext fun t => (congrArg (fun N => N i j) (he t)).symm
  exact he'.symm ▸ (A i j).property

/-- The local analytic marking of the level over `B.cp / t` gives the `localLift`
field of `Ends` for both directions of the actual endpoint steps
(`trcal.tex` 289–312, [M] 8121–8227, `Proof-SeedSquare.md` §4). -/
theorem localLift_fibreLit {B : BlaschkeData} (a : S.A →+* ℂ) (c : ℂ) {n : ℕ}
    (v : Fin (n + 1) → P.F.A →+* ℂ)
    (nz : ∀ z ∈ B.field, z ≠ 0)
    (hfree : ∀ z ∈ B.field, ∀ i ∈ S.C.holes, c + B.cp / z ≠ a i)
    (z : ℂ) (hz : z ∈ B.field) :
    ∃ y : ℂ → P.F.A →+* ℂ, ∀ᶠ t in 𝓝 z,
      fibreLit P a c (B.cp / t) (y t) ∧ ∀ b,
        AnalyticAt ℂ (fun u => enterStep σ ρ D m v b (y u)) t ∧
          AnalyticAt ℂ (fun u => leaveStep σ ρ D m v b (y u)) t := by
  obtain ⟨y, hy⟩ := exists_analytic_fibreLit P a c
    (analyticAt_const.div analyticAt_id (nz z hz)) (hfree z hz)
  refine ⟨y, hy.mono fun t ht => ⟨ht.1, fun b => ⟨?_, ?_⟩⟩⟩
  · exact analyticAt_step σ ρ D m ht.2 (fun _ => analyticAt_const)
  · exact analyticAt_step σ ρ D m (fun _ => analyticAt_const) ht.2

end
end SectionConjecture.LogBound.MovingGates.Vertical
