import SectionConjecture.LogBound.PointEndpoint.UniformCommonEndpoint
import SectionConjecture.LogBound.TorusExpansion.PointSampleIdentification
import SectionConjecture.LogBound.TorusLevels.BeltIssue
import SectionConjecture.LogBound.LocalSplitting.RightData
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments

/-!
# The common physical point on the issued mesh

Read the ordinary torus coordinates through the same member of the
paired fibre. The common sample uses the restriction of the arc phase
to the shared axes. For varying centres a pointwise bound uses the
perturbation radii already paid for by the marked sample.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates
open scoped Classical

/-- The sample may use the decidable equality of a concrete sum of
alphabets. The Taylor reading fixes its equality tests before the
alphabet is specialized. -/
theorem lift_value_of_decidableEq {k R I Z J K T : Type} [CommRing k] [CommRing R]
    [Algebra (MvPolynomial I k) R] [Fintype Z] [Fintype J] [Field K]
    [dZ : DecidableEq Z] [dJ : DecidableEq J]
    {q : R →+* qbar} {η : I → Option Z} {d : Axes J} {E : IntermediateField ℚ qbar}
    (l : Receiver.Lift k q η) (u : Axes.Inputs d E Z) (entry : T → R)
    {φ : K →+* qbar} {N : ℕ} {A : PointEndpoint.Chart T φ u.subst N}
    (hf : ∀ t, A.f t = l.series (entry t)) (τ : qbar →+* ℂ)
    {e : J → ℕ+} {g : J → ℝ} {z : J → ℂ}
    (price : A.Prices (Emb.ofCompleted none τ) e g)
    (hz : ∀ j, ‖z j‖ < rad e g j) (t : T) :
    (sample price hz).value t = eval τ z (l.read u (entry t)) := by
  have hZ : dZ = Classical.typeDecidableEq Z := Subsingleton.elim _ _
  have hJ : dJ = Classical.typeDecidableEq J := Subsingleton.elim _ _
  subst dZ
  subst dJ
  exact lift_value (A := A) l u entry hf τ price hz t

end SectionConjecture.LogBound.PointEndpoint.Chart

namespace SectionConjecture.LogBound.TorusExpansion

open SAV AV Division TorusCharts InverseChart Filter
open OAI.NumberTheory.Transcendence Arith VolumeComparison Puiseux
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver TraceCharts MovingGates PriceChange.RoleSlots
open LocalSplitting.Receiver.Pullback
open scoped Classical

attribute [local instance] PairPatch.ring PairPatch.alg

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
    {σ τ : Type} {u : σ → O.R} {V : TorusCharts.Values O τ} (ν : Parameters O.origin u)
    (patch : PairPatch O V.den (u ∘ ν.index) ν.coord)
    (H : patch.RightData) (E : Type) [CommRing E] [Algebra (Localization.Away V.den) E]

local notation "baseR" => Localization.Away V.den
local notation "ringC" => Cover patch.plus.toRingHom E
local notation "incl" => fromCover patch.plus.toRingHom E

/-- This is the restriction equality of the actual common pairing.
The result is independent of the sheet above the paired base point. -/
theorem paired_common_entry (q : ringC →+* qbar)
    (ι : qbar →+* ℂ) (χ : k →+* qbar) (ψ : k →+* ℂ)
    (v : O.R →ₐ[k] k) (hv : IsUnit (v V.den))
    (x : Sol (Fractions.lift V.den v hv).toRingHom E)
    (paired : q.comp incl = χ.comp x.toRingHom) (agree : ι.comp χ = ψ) (j : τ) :
    ι (q (incl (algebraMap baseR E (V.coord j).val))) = ψ (V.atPoint v hv j) := by
  have h := RingHom.congr_fun paired (algebraMap baseR E (V.coord j).val)
  exact (congrArg ι h).trans ((congrArg (fun a => ι (χ a)) (x.commutes (V.coord j).val)).trans
    (RingHom.congr_fun agree (V.atPoint v hv j)))

set_option maxHeartbeats 400000 in
/-- For a fixed common lift the threshold precedes the mesh, the
embeddings, the order of the roots, and the held values. -/
theorem eventually_belt_common [Finite τ] {bound : ℝ} (hb : 0 ≤ bound) (q : ringC →+* qbar) :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → ringC := fun j => incl (algebraMap baseR E (V.coord j).val)
    ∀ (f : Receiver.Lift k q (freeze : ν.J ⊕ ν.J → Option ν.J))
      (D : Receiver.Control f.map entry), ∀ᶠ κ : ℝ in atTop,
    ∀ {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
      (s : ℝ) (j₀ : ν.J ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      bound + 3 ≤ belt.dep.delta.val →
    ∀ (ι : qbar →+* ℂ) (χ : k →+* qbar) (ψ : k →+* ℂ)
      (v : O.R →ₐ[k] k) (hv : IsUnit (v V.den)) (x : Sol (Fractions.lift V.den v hv).toRingHom E),
      q.comp incl = χ.comp x.toRingHom → ι.comp χ = ψ →
    ∀ (E₀ : IntermediateField ℚ qbar),
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∀ {g : Common Δ → ℝ} (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖z j‖ < rad e g j), ∀ j,
      ‖(PointEndpoint.Chart.sample price hz).value j - ψ (V.atPoint v hv j)‖ ≤
        Real.exp (-(bound * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry f D
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    PointEndpoint.Chart.eventual_physical_common f entry D hb] with κ hk estimate
  intro a charge Δ _ o n r belt s j₀ ξ σ₀ κ₀ hδ ι χ ψ v hv x paired agree E₀
    e depth F K₀ _ φ N chart hf z g price hz j
  have centre : ι (q (entry j)) = ψ (V.atPoint v hv j) :=
    paired_common_entry (V := V) ν patch E q ι χ ψ v hv x paired agree j
  have val := PointEndpoint.Chart.lift_value_of_decidableEq (A := chart) f F entry hf ι price hz j
  refine (congrArg₂ (fun a b : ℂ => ‖a - b‖) val centre.symm).trans_le ?_
  exact estimate ι (d := axes) (E := E₀) (e := e) (δ := fun i => perturb (j₀ i))
    (hd := fun i => perturb_free (j₀ i)) chart hf depth (ξ ∘ shared) σ₀ κ₀
    (fun _ => mul_le_mul_of_nonneg_right hδ hk) j

set_option maxHeartbeats 400000 in
/-- At a variable centre the paid radii can be used directly. Only the
perturbation slots have to gain depth. The held values are unchanged. -/
theorem belt_common_at {bound κ : ℝ} (hb : 0 ≤ bound) (hk : 0 ≤ κ) (q : ringC →+* qbar) :
    letI := coordinates (k := k) patch.plus.toRingHom E H.args
    let entry : τ → ringC := fun j => incl (algebraMap baseR E (V.coord j).val)
    ∀ (f : Receiver.Lift k q (freeze : ν.J ⊕ ν.J → Option ν.J))
      {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
      (s : ℝ) (j₀ : ν.J ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ),
      bound + 3 ≤ belt.dep.delta.val →
    ∀ (ι : qbar →+* ℂ) (χ : k →+* qbar) (ψ : k →+* ℂ)
      (v : O.R →ₐ[k] k) (hv : IsUnit (v V.den)) (x : Sol (Fractions.lift V.den v hv).toRingHom E),
      q.comp incl = χ.comp x.toRingHom → ι.comp χ = ψ →
      (∀ j, ‖ψ (V.atPoint v hv j)‖ ≤ Real.exp κ) →
    ∀ (E₀ : IntermediateField ℚ qbar),
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart τ φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∀ {g : Common Δ → ℝ} (price : chart.Prices (Emb.ofCompleted none ι) e g)
      (hz : ∀ j, ‖z j‖ < rad e g j), (∀ i, g (perturb (j₀ i)) ≤ 2 * κ) →
    ∀ j, ‖(PointEndpoint.Chart.sample price hz).value j - ψ (V.atPoint v hv j)‖ ≤
      Real.exp (-(bound * κ)) := by
  let := coordinates (k := k) patch.plus.toRingHom E H.args
  intro entry f a charge Δ _ o n r belt s j₀ ξ σ₀ κ₀ hδ ι χ ψ v hv x paired agree size E₀
    e depth F K₀ _ φ N chart hf z g price hz paid j
  obtain ⟨w, room, free, _⟩ :=
    PointEndpoint.held_depths axes e g depth (ξ ∘ shared) σ₀ κ₀ hz
  have centre : ι (q (entry j)) = ψ (V.atPoint v hv j) :=
    paired_common_entry (V := V) ν patch E q ι χ ψ v hv x paired agree j
  have gain (i : ν.J) : bound * κ + κ + g (perturb (j₀ i)) ≤ w (perturb (j₀ i)) := by
    rw [free _ (perturb_free _)]
    change _ ≤ belt.dep.delta.val * κ
    linarith only [paid i, mul_le_mul_of_nonneg_right hδ hk]
  have norm : ‖ι (q (entry j))‖ ≤ Real.exp κ := by rw [centre]; exact size j
  have val := PointEndpoint.Chart.lift_value_of_decidableEq (A := chart) f F entry hf ι price hz j
  refine (congrArg₂ (fun a b : ℂ => ‖a - b‖) val centre.symm).trans_le ?_
  exact PointEndpoint.Chart.read_sub_centre_le (C := bound * κ) (M := κ) (D := chart)
    f F entry hf ι price hz room j norm
    (PointEndpoint.Chart.common_gain (g := g) (h := w) (C := bound * κ + κ)
      (d := axes) (E := E₀) (e := e) (δ := fun i => perturb (j₀ i))
      (hd := fun i => perturb_free (j₀ i)) chart (by positivity) gain j)

/-- Join the same endpoint sample to the constant ordinary powers.
The target has the ordering of the reserved chart's ordinary tuple. -/
theorem joined_belt_common {J M L : Type} [Fintype M] [Field L]
    {N : ℕ} {φ : L →+* qbar} {w : M → ℂ} {e : M → ℕ+} {g : M → ℝ}
    (ι : qbar →+* ℂ) (χ : k →+* qbar) (ψ : k →+* ℂ) (agree : ι.comp χ = ψ)
    (v : O.R →ₐ[k] k) (hv : IsUnit (v V.den)) (ordinary : J → k)
    (P : J → L) (hP : ∀ i, P i ≠ 0) (power : ∀ i, φ (P i ^ N) = χ (ordinary i))
    (hz : ∀ j, ‖w j‖ < rad e g j)
    (A : PointRoots.Sample τ N ((Emb.ofCompleted none ι).cHom.comp φ) w e g)
    {κ bound x : ℝ}
    (endpoint : ∀ j, ‖A.value j - ψ (V.atPoint v hv j)‖ ≤ Real.exp (-(bound * κ)))
    (fit : Real.exp (-(bound * κ)) ≤ Real.exp (-(x + κ))) :
    let σ₀ := (Emb.ofCompleted none ι).cHom.comp φ
    let point := ψ ∘ Sum.elim ordinary (V.atPoint v hv)
    ∀ i, ‖(PointArc.join (PointArc.constant P hP hz N σ₀) A).value i - point i‖ ≤
      Real.exp (-(x + κ)) := by
  intro σ₀ point
  refine PointArc.joined_common_near P hP hz A point ?_ (fun j => (endpoint j).trans fit)
  intro i
  change ((Emb.ofCompleted none ι).cHom.comp φ) (P i ^ N) = ψ (ordinary i)
  rw [RingHom.comp_apply, Emb.cHom_ofCompleted, power]
  exact RingHom.congr_fun agree _

end SectionConjecture.LogBound.TorusExpansion

namespace SectionConjecture.LogBound.PointEndpoint.Chart

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux Arith
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds MarkedCharts
open LocalSplitting Receiver MovingGates TraceCharts PriceChange.RoleSlots
open scoped Classical

variable {k R I Z T : Type} [CommRing k] [CommRing R] [Algebra (MvPolynomial I k) R]
    [Fintype Z] {q : R →+* qbar} {η : I → Option Z}

set_option maxHeartbeats 400000 in
/-- Obtain the paid radii for the pointwise common comparison from the
slope and the reciprocal bound at this centre. The radius on every
designated perturbation is exactly twice the stage scale. -/
theorem belt_common_prices (f : Receiver.Lift k q η) (entry : T → R)
    (D : Receiver.Control f.map entry) (ι : qbar →+* ℂ) {κ : ℝ} (hk : 0 < κ)
    (slope : D.slope (Emb.ofCompleted none ι) + 11 + geo (fun _ : Z => 1) (fun _ => 1) ≤ κ)
    (inv : ∀ j, ‖(ι (q (entry j)))⁻¹‖ ≤ Real.exp κ)
    {a charge : ℝ} {Δ : Type} [Fintype Δ] {o n r : ℕ} (belt : BeltAxes Δ o n r a charge)
    (s : ℝ) (j₀ : Z ↪ Δ) (ξ : Arc Δ → Circle) (σ₀ κ₀ : ℂ)
    (hδ : 2 < belt.dep.delta.val) (E₀ : IntermediateField ℚ qbar) :
    let e := belt.ord.common (Δ := Δ)
    let depth := belt.dep.common (Δ := Δ) κ s
    let F := Axes.common E₀ e (fun i => perturb (j₀ i)) (fun i => perturb_free (j₀ i))
    ∀ {K₀ : Type} [Field K₀] {φ : K₀ →+* qbar} {N : ℕ}
      (chart : PointEndpoint.Chart T φ F.subst N), (∀ j, chart.f j = f.series (entry j)) →
    let z := holdSample axes σ₀ κ₀ (tint e depth (ξ ∘ shared))
    ∃ g : Common Δ → ℝ, chart.Prices (Emb.ofCompleted none ι) e g ∧
      (∀ j, ‖z j‖ < rad e g j) ∧ ∀ i, g (perturb (j₀ i)) ≤ 2 * κ := by
  intro e depth F K₀ _ φ N chart hf z
  obtain ⟨g, _, strict, _, _, atSlot⟩ :=
    PointEndpoint.held_arch_slopes axes e depth (ξ ∘ shared) σ₀ κ₀ (2 * κ)
  have eq (i) : g (perturb (j₀ i)) = 2 * κ :=
    (atSlot _ (perturb_free _) (mul_lt_mul_of_pos_right hδ hk)).1
  refine ⟨g, common_arch_prices (d := axes) (E := E₀) (e := e) (δ := fun i => perturb (j₀ i))
    (hd := fun i => perturb_free (j₀ i)) f entry D ι chart hf ?_, strict, fun i => (eq i).le⟩
  intro j i
  rw [eq]
  let v := Emb.ofCompleted none ι
  have norm : ‖v.cHom ((q (entry j))⁻¹)‖ ≤ Real.exp κ := by
    unfold v
    rw [Emb.cHom_ofCompleted, map_inv₀]
    exact inv j
  have hlog : Real.log ‖v.cHom ((q (entry j))⁻¹)‖ ≤ κ := by
    by_cases zero : ‖v.cHom ((q (entry j))⁻¹)‖ = 0
    · rw [zero, Real.log_zero]
      exact hk.le
    exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm zero))).mpr norm
  have disc : discount v N (q (entry j)) ≤ 10 + κ := by
    change max 0 (10 * 1 + Real.log ‖v.cHom ((q (entry j))⁻¹)‖) ≤ _
    exact max_le (by positivity) (by linarith only [hlog])
  change D.slope v + 1 + (geo (fun _ : Z => 1) (fun _ => 1) + discount v N (q (entry j))) ≤ _
  change D.slope v + 11 + geo (fun _ : Z => 1) (fun _ => 1) ≤ κ at slope
  linarith only [slope, disc]

end SectionConjecture.LogBound.PointEndpoint.Chart
