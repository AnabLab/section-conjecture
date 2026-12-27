import SectionConjecture.LogBound.TraceCharts.MarkReading
import SectionConjecture.LogBound.MovingGates.Lit
import SectionConjecture.LogBound.PadicMatch.Base

/-!
# The marking of the sampled vertex

At an ordinary vertex the arc is zero. Keep only the terms of
root exponent zero. At a cusp the arc is X and we keep the full
mixed marking, including its possible poles.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts.EndpointBase

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open VolumeComparison Puiseux Arith MarkedCharts Polynomial Metric Filter Set MovingGates
open scoped Classical

variable {S : Bottom} {M : MarkedChart S} {U : Coords S} (L : M.RoomLift U)

private theorem exists_vertex :
    ∃ χ : M.F.A →+* Puiseux U.Var qbar, ∀ f i,
      (χ f).coeff i =
        if S.c ∈ S.C.holes ∨ i none = 0 then (L.marking f).coeff i else 0 := by
  by_cases h : S.c ∈ S.C.holes
  · exact ⟨L.marking, fun _ _ => (ite_eq_left (Or.inl h)).symm⟩
  have hn (f) (i) (hi : i ∈ (L.marking f).support) : 0 ≤ i := by
    obtain ⟨x, hx⟩ := ordinary_series L h f
    rw [hx] at hi
    by_contra hi'
    exact hi (coeff_sew_of_not_nonneg (L.δ x) hi')
  obtain ⟨g, hg⟩ := PadicMatch.exists_sew_comp L.marking hn
  let d : U.Var → qbar := fun j => if j = none then 0 else 1
  refine ⟨(sew U.Var qbar).comp ((MvPowerSeries.rescale d).comp g), fun f i => ?_⟩
  simp only [← hg, RingHom.comp_apply, h, false_or]
  by_cases hi : 0 ≤ i
  · obtain ⟨n, rfl⟩ := (Sew.mem_range_extend i).mpr hi
    rw [coeff_sew, coeff_sew, MvPowerSeries.coeff_rescale, Finsupp.prod]
    by_cases hn : n none = 0
    · rw [ite_eq_left (show Sew.extend U.Var n none = 0 by simp [Sew.extend, hn]),
        Finset.prod_eq_one, one_mul]
      intro j hj
      have hj' : j ≠ none := fun he => Finsupp.mem_support_iff.mp hj (he.symm ▸ hn)
      simp [d, hj']
    rw [ite_eq_right (show Sew.extend U.Var n none ≠ 0 by simp [Sew.extend, hn]),
      Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hn), zero_mul]
    simp [d, hn]
  simp [coeff_sew_of_not_nonneg _ hi]

/-- The room marking for the actual arc of this vertex. -/
def vertexMarking : M.F.A →+* Puiseux U.Var qbar := (exists_vertex L).choose

/-- On a cusp keep the whole Laurent series. At an ordinary
vertex the chosen arc retains exactly the root exponent zero. -/
theorem coeff_vertexMarking (f : M.F.A) (i : U.Var → ℤ) :
    (vertexMarking L f).coeff i =
      if S.c ∈ S.C.holes ∨ i none = 0 then (L.marking f).coeff i else 0 :=
  (exists_vertex L).choose_spec f i

/-- Evaluation on the original mixed chart, setting the root argument
to zero precisely at ordinary vertices. -/
theorem eval_vertexMarking (σ : qbar →+* ℂ) (w : U.Var → ℂ) (τ : ℂ) (f : M.F.A) :
    eval σ (τ • w) (vertexMarking L f) =
      eval σ (τ • (fun j : U.Var => j.elim
        (if S.c ∈ S.C.holes then w none else 0) (fun k => w (some k)))) (L.marking f) := by
  apply tsum_congr
  intro i
  rw [term, term, show (vertexMarking L f).coeff i = _ from (exists_vertex L).choose_spec f i]
  simp only [mon, Fintype.prod_option, Pi.smul_apply, Option.elim_none, Option.elim_some,
    smul_eq_mul]
  by_cases h : S.c ∈ S.C.holes
  · simp [h]
  by_cases hi : i none = 0
  · simp [h, hi]
  simp [h, hi, zero_zpow _ hi]

/-- The restriction belongs to the original route on the common
chart, whose root order can differ from the ordinary order. -/
theorem isVertex_vertexMarking (M : MarkedChart S) (U : Coords S)
    {c : S.A} {h : Clear S.C c M.q} {e : ℕ+} {p : Pitch S.C c M.G e}
    (L : (M.atVertex c h e p).RoomLift (U.withVertex c)) (he : c ∈ S.C.holes → e = M.e) :
    IsVertex M U c (if c ∈ S.C.holes then Polynomial.X else 0)
      (vertexMarking (M := M.atVertex c h e p) (U := U.withVertex c) L) := by
  have hc (f) (i : U.Var → ℤ) :
      (vertexMarking (M := M.atVertex c h e p) (U := U.withVertex c) L f).coeff i =
      if c ∈ S.C.holes ∨ i none = 0 then (L.marking f).coeff i else 0 :=
    (exists_vertex L).choose_spec f i
  have hz (x : S.A) (i : U.Var → ℤ) (hi : i none ≠ 0) :
      (U.baseSeries M.q x).coeff i = 0 :=
    Classical.byContradiction fun hn => hi (baseSeries_support U M.q x i hn).2
  constructor
  · intro x
    refine HahnSeries.ext (funext fun i => ?_)
    erw [hc, L.isMixed.base]
    split
    · rfl
    · rename_i hh
      exact (hz _ i (mt Or.inr hh)).symm
  · have line : L.marking (algebraMap S.C.B M.F.A S.C.w) =
        U.baseSeries M.q c + U.zRoot ^ e.val := L.isMixed.line
    refine HahnSeries.ext (funext fun i => ?_)
    erw [hc, line, vertexLine]
    by_cases hh : c ∈ S.C.holes
    · simp [hh, he hh]
    by_cases hi : i none = 0
    · have hne : pinJ (none : U.Var) e 1 ≠ i := by
        intro hi'
        have he' := congrFun hi' none
        simp [pinJ, hi, e.pos.ne'] at he'
      simp [hh, hi, zRoot_pow_eq, Ne.symm hne]
    simp [hh, hi, hz _ _ hi]

variable (σ₀ : qbar →+* ℂ) {w : U.Var → ℂ}
  {ι : Type} [Fintype ι] {ρ : ℝ} {a : (ι → ℂ) → S.A →+* ℂ}
  {t : (ι → ℂ) → ℂ} {p₀ : L.r.D →+* ℂ}

/-- The price applies to the marking after restricting to the actual arc.
The room's own convergence radius is needed only near zero. -/
theorem continued_vertex
    (hsmall : ∃ r > 0, ∀ z : U.Var → ℂ, (∀ i, ‖z i‖ < r) →
      (∀ x, Absolute σ₀ z (RoomEndpoint.series L x)) ∧
      (z none ≠ 0 → ∀ f, Absolute σ₀ z (L.marking f)))
    (Sh : DiskSheets L.r.E 0 ρ (RoomMarks.baseFamily L.r a t p₀))
    (ha : ∀ f, ContinuousOn (fun y => a y f) (Metric.ball 0 ρ))
    (hshade : ∀ y ∈ Metric.ball 0 ρ, (shade S.C S.c M.e).eval₂ (a y) (t y) ≠ 0)
    {emb : ℂ → ι → ℂ} (hemb : AnalyticOnNhd ℂ emb (Metric.closedBall 0 1))
    (hmaps : Set.MapsTo emb (Metric.closedBall 0 1) (Metric.ball 0 ρ))
    (hau : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, ∀ i,
      a (emb τ) (U.u i) = σ₀ (M.q (U.u i)) + τ * w (some i))
    (ht : ∀ τ ∈ Metric.closedBall (0 : ℂ) 1, t (emb τ) =
      τ * (if S.c ∈ S.C.holes then w none else 0))
    (hw : w none ≠ 0)
    (he : emb 0 = 0) (hρ : 0 < ρ)
    (δ : L.r.E →+* ℂ)
    (hδ : ∀ x, δ (algebraMap L.r.D L.r.E x) = RoomMarks.baseFamily L.r a t p₀ 0 x)
    (hc : ∀ x, δ x = σ₀ (MvPowerSeries.constantCoeff (L.δ x)))
    {ink : Ink U.Var} {e : U.Var → ℕ+} (hp : Runs ink e none (vertexMarking L))
    {r : U.Var → ℝ} (hr : ∀ j, ink.h (Emb.ofCompleted none σ₀) j < r j)
    (hz : ∀ j, ‖w j‖ < rad e r j) (q₀ : M.F.A →+* ℂ) :
    ∀ f, Absolute σ₀ w (vertexMarking L f) ∧
      RoomMarks.continued L.r (RoomMarks.baseFamily L.r a t p₀) ρ δ q₀ (emb 1) f =
        eval σ₀ w (vertexMarking L f) := by
  obtain ⟨c, hlt, habs⟩ := hp.sample_corner σ₀ hr hz hw
  obtain ⟨d, hd, h⟩ := hsmall
  intro f
  rw [RoomMarks.continued_eq_sheetMarks L.r Sh hρ δ hδ q₀ (hmaps (by simp))]
  let v : U.Var → ℂ := fun j => j.elim
    (if S.c ∈ S.C.holes then w none else 0) (fun k => w (some k))
  have hv (h : S.c ∈ S.C.holes) : v none ≠ 0 := by simpa [v, h] using hw
  refine ⟨(habs f).1, (eval_vertex_of_germ L σ₀ (w := v)
    ⟨d, hd, fun z hz hn => ⟨(h z hz).1, ?_⟩⟩ Sh ha hshade hemb hmaps hau ht hv _
    (fun x => ?_) q₀ f (fun τ => eval_vertexMarking L σ₀ w τ f)
    (habs f).1 (habs f).2 hlt).symm⟩
  · by_cases hz₀ : z none = 0
    · intro y
      obtain ⟨x, hx⟩ := ordinary_series L (fun h => hn h hz₀) y
      rw [hx]
      exact (h z hz).1 x
    exact (h z hz).2 hz₀
  · rw [he, Sh.b_through, hc]

end

end SectionConjecture.LogBound.TraceCharts.EndpointBase
