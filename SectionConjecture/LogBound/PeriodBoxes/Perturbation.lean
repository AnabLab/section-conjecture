import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import OAI.NumberTheory.Transcendence.MixedTate.AV.XInvariant
import SectionConjecture.LogBound.PeriodBoxes.TraceBasis

/-!
# Ground coordinates for the deep perturbation

Trperiod 981–997, trmark 119–145, Lemma 22.4 and addendum
Propositions 41–42. Choose functions over the ground field with
differentials dual to a rational Lie basis. In the induced complex
Lie coordinates the derivative at zero is the identity. Invert this
one chart before any choices of alternative, marked lift or label.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes

noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence
open Vertical AGp Topology Filter Trace TraceRows

variable {F : Type} [Field F] {A : AbVar F} {g : ℕ}

/-- Regular functions near zero with prescribed rational first jets. -/
structure Origin (A : AbVar F) (g : ℕ) where
  b : Module.Basis (Fin g) F (model A).ratLie
  f : Fin g → (model A).alg.X.Raw
  regular : ∀ i, (model A).alg.X.RegAt (0 : (model A).ratPt).val.support (f i)
  dual : ∀ i (v : (model A).ratLie), v.tan.raw (f i) = b.equivFun v i

namespace Origin

/-- The choice of the functions precedes the choice of embedding. -/
theorem exists_of_dim (hd : topologicalKrullDim A.sch.left = (g : WithBot ℕ∞)) :
    Nonempty (Origin A g) := by
  have h : Module.finrank F (model A).ratLie = g := by
    rw [model_dimension] at hd
    unfold AGp.ratLie
    rw [AGp.finrank_lie_eq]
    exact_mod_cast hd
  let b := Module.finBasisOfFinrankEq F (model A).ratLie h
  choose f hf he using fun i => AGp.exists_coord (G := model A)
    ((LinearMap.proj i).comp b.equivFun.toLinearMap)
  exact ⟨⟨b, f, hf, he⟩⟩

variable (q : Origin A g)

section Extension

variable {K : Type} [Field K] [Algebra F K]

/-- Subtract the value at zero in exactly the same functions over
every extension. -/
def coords (x : (model A).pt (base F K)) (i : Fin g) : K :=
  x.val.eval (q.f i) - (0 : (model A).pt (base F K)).val.eval (q.f i)

@[simp] theorem coords_zero : q.coords (0 : (model A).pt (base F K)) = 0 := by
  funext i
  simp [coords]

theorem regular_zero (i : Fin g) :
    (model A).alg.X.RegAt (0 : (model A).pt (base F K)).val.support (q.f i) := by
  rw [AGp.support_zero_pt]
  exact q.regular i

/-- Compatibility with every field embedding over the ground field,
including the constant subtracted at zero. -/
theorem coords_map {L : Type} [Field L] [Algebra F L] (σ : K →ₐ[F] L)
    (x : A.Point K) (i : Fin g) :
    q.coords (points A L (A.map σ x)) i = σ (q.coords (points A K x) i) := by
  rw [points_map, coords, coords, val_map,
    ← (model A).map_zero_val σ.toRingHom (base_map σ),
    Scheme.pt.eval_map, Scheme.pt.eval_map, map_sub]
  rfl

/-- The same differentials give coordinates on the entire Lie
algebra after scalar extension. -/
theorem dual_extend (i : Fin g) (v : (model A).Lie (base F K)) :
    Lie.eval (model A) (base F K) (q.f i) v =
      (AGp.extendBasis (base F K) q.b).equivFun v i := by
  have he : Lie.eval (model A) (base F K) (q.f i) =
      (LinearMap.proj i).comp (AGp.extendBasis (base F K) q.b).equivFun.toLinearMap := by
    apply LinearMap.ext_on_range ((model A).span_extend (base F K))
    intro w
    rw [Lie.eval_apply, extend_raw, q.dual]
    exact (equivFun_extend (q := base F K) q.b w i).symm
  exact DFunLike.congr_fun he v

end Extension

variable [Algebra F ℂ]

/-- Complex Lie coordinates obtained by extending the rational basis. -/
def lie : Space g ≃ₗ[ℂ] (model A).Lie (base F ℂ) :=
  (AGp.extendBasis (base F ℂ) q.b).equivFun.symm

/-- The ground coordinates read in Lie space. -/
def read (z : Space g) : Space g := q.coords ((model A).exp (base F ℂ) (q.lie z))

@[simp] theorem read_zero : q.read 0 = 0 := by simp [read]

theorem analytic : AnalyticAt ℂ q.read 0 := by
  let := AGp.ExpTheory.assembled
  let L := q.lie.toContinuousLinearEquiv
  apply AnalyticAt.pi
  intro i
  have ha := AGp.analyticAt_exp (L 0) (q.f i) (by
    rw [map_zero, map_zero]
    exact q.regular_zero i)
  exact (ha.comp (L.analyticAt 0)).sub analyticAt_const

theorem derivative : HasFDerivAt q.read (ContinuousLinearMap.id ℂ (Space g)) 0 := by
  let := AGp.ExpTheory.assembled
  let L := q.lie.toContinuousLinearEquiv
  have h (i : Fin g) :
      HasFDerivAt (fun x => q.read x i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i) 0 := by
    have ha := AGp.hasFDerivAt_exp (L 0) (q.f i) (by
      rw [map_zero, map_zero]
      exact q.regular_zero i)
    have he : (derivRaw ((model A).exp (base F ℂ) (L 0)) (q.f i)).toContinuousLinearMap.comp
        L.toContinuousLinearMap =
          ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i := by
      rw [map_zero, map_zero, derivRaw_zero]
      ext v
      change Lie.eval (model A) (base F ℂ) (q.f i) (q.lie v) = v i
      rw [q.dual_extend, lie, LinearEquiv.apply_symm_apply]
    rw [← he]
    exact (ha.comp 0 L.hasFDerivAt).sub_const _
  exact hasFDerivAt_pi.mpr h

private theorem strict :
    HasStrictFDerivAt q.read
      (ContinuousLinearEquiv.refl ℂ (Space g) : Space g →L[ℂ] Space g) 0 := by
  have h := q.analytic.hasStrictFDerivAt
  rw [q.derivative.fderiv] at h
  exact h

/-- The perturbation in complex Lie coordinates. Only its germ
at zero is used. -/
def κ : Space g → Space g :=
  HasStrictFDerivAt.localInverse q.read (ContinuousLinearEquiv.refl ℂ (Space g)) 0 q.strict

@[simp] theorem center : q.κ 0 = 0 := by
  simpa only [κ, q.read_zero] using q.strict.localInverse_apply_image

theorem analytic_κ : AnalyticAt ℂ q.κ 0 := by
  have h : AnalyticAt ℂ q.κ (q.read 0) :=
    (q.strict.toOpenPartialHomeomorph q.read).analyticAt_symm'
      (i := ContinuousLinearEquiv.refl ℂ (Space g))
      q.strict.mem_toOpenPartialHomeomorph_source q.analytic q.derivative.fderiv
  rwa [q.read_zero] at h

theorem derivative_κ : fderiv ℂ q.κ 0 = ContinuousLinearMap.id ℂ (Space g) := by
  have h : HasFDerivAt q.κ (ContinuousLinearMap.id ℂ (Space g)) (q.read 0) :=
    q.strict.to_localInverse.hasFDerivAt
  rw [q.read_zero] at h
  exact h.fderiv

/-- The perturbation as a point on the original group. -/
def ξ (δ : Space g) : (model A).pt (base F ℂ) :=
  (model A).exp (base F ℂ) (q.lie (q.κ δ))

@[simp] theorem ξ_zero : q.ξ 0 = 0 := by simp [ξ]

theorem coords_ξ : ∀ᶠ δ in 𝓝 (0 : Space g), q.coords (q.ξ δ) = δ := by
  have h := q.strict.eventually_right_inverse
  rw [q.read_zero] at h
  exact h

private theorem parametrizes :
    Filter.map (fun z => (model A).exp (base F ℂ) (q.lie z)) (𝓝 0) = 𝓝 0 := by
  let := AGp.ExpTheory.assembled
  let L := q.lie.toContinuousLinearEquiv
  obtain ⟨e, he, he'⟩ := AGp.exp_chart (L 0)
  change Filter.map ((model A).exp (base F ℂ) ∘ L) (𝓝 0) = _
  have hL : Filter.map L (𝓝 0) = 𝓝 (L 0) := L.toHomeomorph.map_nhds_eq _
  have heq : Filter.map e (𝓝 (L 0)) = 𝓝 (e (L 0)) := e.toOpenPartialHomeomorph.map_nhds_eq he
  rw [← Filter.map_map, hL, ← he', heq]
  change 𝓝 (e (L 0)) = _
  rw [he', map_zero, map_zero]

theorem ξ_coords : ∀ᶠ p in 𝓝 (0 : (model A).pt (base F ℂ)), q.ξ (q.coords p) = p := by
  rw [← q.parametrizes, eventually_map]
  filter_upwards [q.strict.eventually_left_inverse] with z hz
  change (model A).exp (base F ℂ) (q.lie (q.κ (q.read z))) = _
  exact congrArg (fun u => (model A).exp (base F ℂ) (q.lie u)) hz

private theorem small_angles {S : Set (Space g)} (h : S ∈ 𝓝 0) :
    ∀ᶠ K : ℝ in atTop, ∀ θ, Trace.angle K θ ∈ S := by
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hr)] with K hK θ
  apply hu
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ?_ hK
  apply (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr
  intro i
  simp [Trace.angle, torusMap, Complex.norm_exp]

/-- For every sufficiently deep perturbation, recover its original
coordinates simultaneously at all angles. -/
theorem angles :
    ∀ᶠ K : ℝ in atTop, ∀ θ, q.coords (q.ξ (Trace.angle K θ)) = Trace.angle K θ :=
  small_angles q.coords_ξ

/-- A single neighbourhood of the group origin suffices for every
unperturbed arc endpoint. The lift of that endpoint is chosen before
varying the angles of the perturbation. -/
theorem arc {C : Set (Space g)} (hC : C ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : (model A).pt (base F ℂ)), ∀ᶠ K : ℝ in atTop,
      ∀ p ∈ V, ∃ z : Space g, (model A).exp (base F ℂ) (q.lie z) = p ∧
        ∀ θ, z + q.κ (Trace.angle K θ) ∈ C ∧
          (model A).exp (base F ℂ) (q.lie (z + q.κ (Trace.angle K θ))) =
            p + q.ξ (Trace.angle K θ) := by
  obtain ⟨U, hU, hsum⟩ := exists_nhds_zero_half hC
  let P := fun z => (model A).exp (base F ℂ) (q.lie z)
  have hP : P '' U ∈ 𝓝 0 := by
    rw [← q.parametrizes]
    exact Filter.image_mem_map hU
  have ht : Tendsto q.κ (𝓝 0) (𝓝 0) := by
    simpa only [q.center] using q.analytic_κ.continuousAt.tendsto
  refine ⟨P '' U, hP, ?_⟩
  filter_upwards [small_angles (ht hU)] with K hk p hp
  obtain ⟨z, hz, rfl⟩ := hp
  refine ⟨z, rfl, fun θ => ⟨hsum _ hz _ (hk θ), ?_⟩⟩
  rw [map_add, map_add]
  rfl

/-- Supply the perturbation data for the common trace region from
the chosen rational coordinates. -/
def divisors (hg : 0 < g) {ι : Type*} (M : ι → (model A).pt (base F ℂ) → ℝ)
    (h0 : ∀ i, 0 < M i 0)
    (h : ∀ i x, ∃ (f : Space g → ℂ) (w : Space g → ℝ),
      AnalyticAt ℂ f x ∧ ContDiffAt ℝ 2 w x ∧
        ∀ᶠ z in 𝓝 x, M i ((model A).exp (base F ℂ) (q.lie z)) = ‖f z‖ * Real.exp (w z)) :
    Divisors A g ι where
  positive := hg
  u := q.lie
  M := M
  avoids := h0
  chart := h
  κ := q.κ
  analytic := q.analytic_κ
  center := q.center
  inverse := by
    rw [q.derivative_κ]
    exact Function.bijective_id

end Origin
end
end SectionConjecture.LogBound.PeriodBoxes
