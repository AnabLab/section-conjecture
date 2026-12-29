import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import SectionConjecture.LogBound.PeriodBoxes.Embedding
import SectionConjecture.LogBound.TraceRows.CommonRegion

/-!
# Period coordinates for the common trace region

The working box in §23.8 may use any continuous group parametrization
by the real torus. Lift its change of coordinates along the circle
coverings. Only the period basis changes. The complex Lie coordinates
for both endpoints of Lemma 22.4 and the chart for the perturbation stay
fixed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open SAV OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open Vertical AGp.Mark Topology Filter Trace TraceRows

section Lift

variable {n : ℕ}

private theorem unique {f f' : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (hf' : Continuous f')
    (he : ∀ x, mkTorus (f x) = mkTorus (f' x)) (h0 : f 0 = f' 0) :
    f = f' := by
  funext x i
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    ((continuous_apply i).comp hf) ((continuous_apply i).comp hf')
    (funext fun y => congrFun (he y) i) 0 (congrFun h0 i)
  exact congrFun h x

private theorem linear (e : Torus (Fin n) ≃+ Torus (Fin n)) (h : Continuous e) :
    ∃ T : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ), ∀ x, mkTorus (T x) = e (mkTorus x) := by
  have h₁ (i : Fin n) :
      ∃ F : C(Fin n → ℝ, ℝ), F 0 = 0 ∧ ∀ x, (F x : AddCircle (1 : ℝ)) = e (mkTorus x) i := by
    let f : C(Fin n → ℝ, AddCircle (1 : ℝ)) :=
      ⟨fun x => e (mkTorus x) i,
        (continuous_apply i).comp (h.comp isOpenQuotientMap_mkTorus.continuous)⟩
    obtain ⟨F, ⟨h0, hF⟩, _⟩ :=
      (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
        f 0 0 (by simp [f])
    exact ⟨F, h0, fun x => congrFun hF x⟩
  choose F h0 hF using h₁
  let L (x : Fin n → ℝ) (i : Fin n) := F i x
  have hc : Continuous L := continuous_pi fun i => (F i).continuous
  have hl : L 0 = 0 := funext h0
  have he (x) : mkTorus (L x) = e (mkTorus x) := funext fun i => hF i x
  have hadd (x y) : L (x + y) = L x + L y := by
    have eq : (fun u => L (x + u)) = (fun u => L x + L u) := by
      apply unique (hc.comp (continuous_const.add continuous_id)) (continuous_const.add hc)
      · intro u
        change mkTorus (L (x + u)) = mkTorus (L x + L u)
        simp only [he, map_add]
      · change L (x + 0) = L x + L 0
        rw [add_zero, hl, add_zero]
    exact congrFun eq y
  let l : (Fin n → ℝ) →+ (Fin n → ℝ) := ⟨⟨L, hl⟩, hadd⟩
  exact ⟨l.toRealLinearMap hc, he⟩

/-- The lift fixing zero is a real linear equivalence. -/
theorem linearLift (e : Torus (Fin n) ≃+ Torus (Fin n)) (h : Continuous e) :
    ∃ T : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ), ∀ x, mkTorus (T x) = e (mkTorus x) := by
  have h' : Continuous e.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) h).symm.continuous
  obtain ⟨T, ht⟩ := linear e h
  obtain ⟨U, hu⟩ := linear e.symm h'
  have hUT : (fun x => U (T x)) = id := by
    apply unique (U.continuous.comp T.continuous) continuous_id
    · intro x
      rw [Function.comp_apply, hu, ht, e.symm_apply_apply, id]
    · simp
  have hTU : (fun x => T (U x)) = id := by
    apply unique (T.continuous.comp U.continuous) continuous_id
    · intro x
      rw [Function.comp_apply, ht, hu, e.apply_symm_apply, id]
    · simp
  exact ⟨ContinuousLinearEquiv.equivOfInverse T U (congrFun hUT) (congrFun hTU), ht⟩

end Lift

namespace Coordinates

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ}
  (c : Coordinates A (2 * g)) (u : Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ))

/-- The actual torus parametrization of the box. -/
def point (c : Coordinates A (2 * g)) :
    UnitAddTorus (Fin (2 * g)) ≃+ (model A).pt (base F ℂ) :=
  c.loc.symm.trans (points A ℂ)

theorem continuous_point : Continuous c.point := c.cont

/-- For any choice of complex Lie coordinates, recover a period
basis for the working box in those same complex coordinates. -/
theorem periods :
    ∃ B : Trace.Basis g, ∀ x, c.point (project B x) = (model A).exp (base F ℂ) (u x) := by
  let := AGp.ExpTheory.assembled
  have hd : (model A).dim = g := by
    rw [← (model A).finrank_lie_eq (base F ℂ), ← u.finrank_eq]
    simp [Space]
  have hm₀ := (model_abVar A).exists_mark_dim (base F ℂ)
  rw [hd] at hm₀
  obtain ⟨m, hm⟩ := hm₀
  let a := m.torus (model_abVar A).toGood hm
  have ha : Continuous a := m.continuous_torus _ _
  have hc : Continuous c.point.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := c.point.toEquiv) c.continuous_point).symm.continuous
  obtain ⟨T, ht⟩ := linearLift (a.trans c.point.symm) (hc.comp ha)
  let L := (m.real.trans (u.symm.restrictScalars ℝ)).toContinuousLinearEquiv
  refine ⟨T.symm.trans L, fun x => ?_⟩
  change c.point (mkTorus (T (L.symm x))) = _
  rw [ht, AddEquiv.trans_apply, c.point.apply_symm_apply]
  change m.torus (model_abVar A).toGood hm (mkTorus (L.symm x)) = _
  rw [torus_cast]
  change (model A).exp _ (m.real (m.real.symm (u x))) = _
  rw [m.real.apply_symm_apply]

end Coordinates

variable {F : Type} [Field F] [Algebra F ℂ] {A : AbVar F} {g : ℕ} {ι : Type*}

/-- Fixed data of the excluded divisors and perturbation at the
ground embedding, before any working box. -/
structure Divisors (A : AbVar F) (g : ℕ) (ι : Type*) where
  positive : 0 < g
  u : Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ)
  M : ι → (model A).pt (base F ℂ) → ℝ
  avoids : ∀ i, 0 < M i 0
  chart : ∀ i x, ∃ (f : Space g → ℂ) (w : Space g → ℝ),
    AnalyticAt ℂ f x ∧ ContDiffAt ℝ 2 w x ∧
    ∀ᶠ z in 𝓝 x, M i ((model A).exp (base F ℂ) (u z)) = ‖f z‖ * Real.exp (w z)
  κ : Space g → Space g
  analytic : AnalyticAt ℂ κ 0
  center : κ 0 = 0
  inverse : Function.Bijective (fderiv ℂ κ 0)

namespace Divisors

variable (d : Divisors A g ι) (c : Coordinates A (2 * g))

/-- Adapt only the period basis to the chosen box. -/
def sections : SectionChart d.M g where
  positive := d.positive
  B := (c.periods d.u).choose
  point := c.point
  origin := map_zero _
  avoids := d.avoids
  sectionNorm := by
    let B := (c.periods d.u).choose
    intro i
    constructor
    · intro n x
      have he : project B (x + period B n) = project B x := by
        funext j
        have hn : ((n j : ℝ) : AddCircle (1 : ℝ)) = 0 :=
          (AddCircle.coe_eq_zero_iff _).mpr ⟨n j, by simp⟩
        simp only [project, Trace.period, map_add, B.symm_apply_apply, Pi.add_apply,
          AddCircle.coe_add, hn, add_zero]
      exact congrArg (d.M i ∘ c.point) he
    · intro x
      obtain ⟨f, w, hf, hw, he⟩ := d.chart i x
      refine ⟨f, w, hf, hw, ?_⟩
      filter_upwards [he] with z hz
      rw [(c.periods d.u).choose_spec z, hz]
  κ := d.κ
  analytic := d.analytic
  center := d.center
  inverse := d.inverse

/-- The local norm formulas already imply continuity on the group. -/
theorem continuous (i : ι) : Continuous (d.M i) := by
  let := AGp.ExpTheory.assembled
  have hd : (model A).dim = g := by
    rw [← (model A).finrank_lie_eq (base F ℂ), ← d.u.finrank_eq]
    simp [Space]
  obtain ⟨b⟩ := available (A := A) (a := g) (by rw [model_dimension, hd])
  let B := (d.sections b).B
  have hc : Continuous (d.M i ∘ b.point) := by
    rw [isOpenQuotientMap_mkTorus.isQuotientMap.continuous_iff]
    have h := ((d.sections b).sectionNorm i).continuous.comp B.continuous
    change Continuous (fun x => d.M i (b.point (project B (B x)))) at h
    have he (x) : project B (B x) = mkTorus x := by
      funext i
      rw [project, B.symm_apply_apply]
      rfl
    simp_rw [he] at h
    exact h
  have ht : Continuous b.point.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := b.point.toEquiv) b.continuous_point).symm.continuous
  simpa [Function.comp_def] using hc.comp ht

variable [Fintype ι]

/-- This neighbourhood can be imposed before quantifying over all
working boxes, even though their period coordinates are arbitrary. -/
theorem working : good d.M ∈ 𝓝 0 :=
  good_mem_nhds d.M (fun i => (d.continuous i).continuousAt) d.avoids

/-- The compact lift has the given period reading and exponentiates
to the given point in the original complex Lie coordinates. -/
theorem lift (x : A.Point ℂ) (hx : points A ℂ x ∈ good d.M) :
    ∃ y ∈ (d.sections c).region.D, project (d.sections c).region.B y = c.loc x ∧
      (model A).exp (base F ℂ) (d.u y) = points A ℂ x := by
  have he : c.point (c.loc x) = points A ℂ x := by simp [Coordinates.point]
  obtain ⟨y, hy, hp⟩ := (d.sections c).lift (c.loc x)
    (show c.point (c.loc x) ∈ good d.M from he.symm ▸ hx)
  refine ⟨y, hy, hp, ?_⟩
  change project (c.periods d.u).choose y = c.loc x at hp
  rw [← (c.periods d.u).choose_spec, hp, he]

/-- Every conjugate cover may use its own original depth estimates
on the whole domain of this one trace. -/
theorem domain {L : ℝ} {z : Space g} (hz : z ∈ (d.sections c).region.domain L) (i : ι) :
    let p := (model A).exp (base F ℂ) (d.u z)
    0 < d.M i p ∧ -Real.log (d.M i p) < L := by
  dsimp only
  rw [← (c.periods d.u).choose_spec]
  exact (d.sections c).domain hz i

open Marking AffinePackets

variable {K I : Type} [Field K] [Algebra F K]
  {L E : IntermediateField F K} {T : Tower} {x : I → K}
  {G : Graph E x L} {D : Generic A L (2 * g) T.n} {B : D.Charts}
  (P : G.Points B) (s : Sample E (G.model B))
  [Algebra F s.L] [IsScalarTower F E s.L]
  (z : Records (2 * g) T.n) (t : s.L →ₐ[F] ℂ)

/-- One assignment of lifts for the active part of a slice in
`SignedSamples.Covered`. The projection gives the actual period
reading. The translated point is the sum on the original group
for every perturbation, without choosing the lifts anew. -/
theorem records {W : Set ((model A).pt (base F ℂ))} (hw : W ⊆ good d.M) :
    let r := (d.sections c).region
    ∃ v : Records (2 * g) T.D → Space g, ∀ u, accepted (W := W) P s z u t.toRingHom →
      (v u ∈ r.D ∧ project r.B (v u) = c.values P s z t u) ∧
      ∀ δ, c.point (project r.B (v u + r.κ δ)) =
        points A ℂ (A.map t (P.divisionList s z u)) +
          (model A).exp (base F ℂ) (d.u (d.κ δ)) := by
  dsimp only
  have h (u) (hu : accepted (W := W) P s z u t.toRingHom) :
      ∃ v ∈ (d.sections c).region.D, project (d.sections c).region.B v = c.values P s z t u ∧
        (model A).exp (base F ℂ) (d.u v) = points A ℂ (A.map t (P.divisionList s z u)) := by
    obtain ⟨t', he, hh⟩ := hu
    have ht : t' = t := by ext a; exact DFunLike.congr_fun he a
    subst t'
    exact d.lift c _ (hw hh)
  choose! v hv hp hv' using h
  refine ⟨v, fun u hu => ⟨⟨hv u hu, hp u hu⟩, fun δ => ?_⟩⟩
  change c.point (project (c.periods d.u).choose (v u + d.κ δ)) = _
  rw [(c.periods d.u).choose_spec, map_add, map_add, hv' u hu]

end Divisors
end
end SectionConjecture.LogBound.PeriodBoxes
