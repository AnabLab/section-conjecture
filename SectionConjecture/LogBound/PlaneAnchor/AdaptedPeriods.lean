import SectionConjecture.LogBound.PlaneAnchor.PencilBoundary
import SectionConjecture.LogBound.PlaneAnchor.FaceMarking
import SectionConjecture.LogBound.PlaneAnchor.FaceResidue
import SectionConjecture.LogBound.PlaneAnchor.RegularOverlap
import SectionConjecture.LogBound.PlaneAnchor.TimeSlice
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.LogExtension

/-!
# Adapted periods along the base of a plane chart

For Lemma `lem:gen` of trperiod, C2.12–13 of #2721, compare expansions
on a disk transverse to the time-zero face. One turn of the logarithm shows
that the comparison centralizes the residue. Glue in this subgroup to keep
the residue fixed throughout the continuation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open Matrix Filter Topology
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open Transport.FaceMarking

local notation "φ" => algebraMap ℚ ℂ

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem exists_constant_change {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (x₀ : X) (A B : X → Matrix n n ℂ) (hA : Continuous A) (hB : Continuous B)
    (unit : ∀ x, IsUnit (B x)) (h : ∀ x, ∃ g : GL n ℚ, A x = g.val.map φ * B x) :
    ∃ g : GL n ℚ, ∀ x, A x = g.val.map φ * B x := by
  choose g hg using h
  let G (x : X) := A x * (B x)⁻¹
  have hG : Continuous G := hA.matrix_mul (Transport.FaceResidue.continuous_inv hB unit)
  have eval (x : X) : G x = complexify (g x) := by
    change A x * (B x)⁻¹ = complexify (g x)
    have he : A x = complexify (g x) * B x := hg x
    rw [he, Matrix.mul_nonsing_inv_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).1 (unit x))]
  refine ⟨g x₀, fun x ↦ ?_⟩
  have constant : G x = G x₀ :=
    Set.Countable.isTotallyDisconnected (X := n → n → ℂ) countable_range_complexify
      (Set.range G) (Set.range_subset_iff.mpr fun t ↦ ⟨g t, (eval t).symm⟩)
      (isPreconnected_range hG) (Set.mem_range_self x) (Set.mem_range_self x₀)
  have he : complexify (g x) = complexify (g x₀) :=
    (eval x).symm.trans (constant.trans (eval x₀))
  exact (hg x).trans (congrArg (· * B x) he)

/-- A rational change relating two continuous period matrices can be chosen
once on a connected set, even if the matrices are only continuous there. -/
theorem constant_change_on {X : Type} [TopologicalSpace X] {D : Set X}
    (conn : IsConnected D) (A B : X → Matrix n n ℂ)
    (hA : ContinuousOn A D) (hB : ContinuousOn B D)
    (unit : ∀ x ∈ D, IsUnit (B x)) (rel : ∀ x ∈ D, ∃ g : GL n ℚ, A x = g.val.map φ * B x) :
    ∃ g : GL n ℚ, ∀ x ∈ D, A x = g.val.map φ * B x := by
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp conn
  obtain ⟨x, hx⟩ := conn.nonempty
  obtain ⟨g, hg⟩ := exists_constant_change (⟨x, hx⟩ : D) (fun y => A y) (fun y => B y)
    (continuousOn_iff_continuous_domRestrict.mp hA) (continuousOn_iff_continuous_domRestrict.mp hB)
    (fun y => unit y y.property) (fun y => rel y y.property)
  exact ⟨g, fun y hy => hg ⟨y, hy⟩⟩

/-- The rational comparison of two logarithmic expansions commutes with the common residue
and extends to the regular values on the face. -/
theorem compare_regular {N : Matrix n n ℚ} (sq : N * N = 0) (W₁ W₂ : ℂ → Matrix n n ℂ)
    (h : ∀ᶠ w in 𝓝 (0 : ℂ), ContinuousAt W₁ w ∧ ContinuousAt W₂ w ∧
      ∀ z, Puiseux.q z = w → IsUnit ((1 + z • N.map φ) * W₂ w) ∧
        ∃ g : GL n ℚ, (1 + z • N.map φ) * W₁ w = g.val.map φ *
          ((1 + z • N.map φ) * W₂ w)) :
    ∃ g : GL n ℚ, g.val * N = N * g.val ∧ W₁ 0 = g.val.map φ * W₂ 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp h
  let L : Filter ℂ := comap Complex.im atTop
  have : NeBot L := (atTop_neBot : NeBot (atTop : Filter ℝ)).comap_of_range_mem
    (by rw [Complex.range_im]; exact Filter.univ_mem)
  have tq : Tendsto Puiseux.q L (𝓝 0) := by
    rw [Puiseux.q_eq]
    exact (Function.Periodic.qParam_tendsto zero_lt_one).mono_right nhdsWithin_le_nhds
  -- All logarithms over the punctured disk form one connected half-plane.
  let D := {z : ℂ | ‖Puiseux.q z‖ < r}
  have evD : ∀ᶠ z in L, z ∈ D := by
    simpa only [D, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using
      tq.eventually (Metric.ball_mem_nhds (0 : ℂ) hr)
  have conn : IsConnected D := (HodgeMetric.q_convex hr).isConnected evD.exists
  have : ConnectedSpace D := isConnected_iff_connectedSpace.mp conn
  let P (W : ℂ → Matrix n n ℂ) (z : D) := (1 + (z : ℂ) • N.map φ) * W (Puiseux.q z)
  have hD (z : D) := hball (show Puiseux.q (z : ℂ) ∈ Metric.ball 0 r by
    simpa only [D, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using z.property)
  have cq : Continuous (fun z : D ↦ Puiseux.q z) :=
    Puiseux.continuous_q.comp continuous_subtype_val
  have hp (W : ℂ → Matrix n n ℂ) (hw : ∀ z : D, ContinuousAt W (Puiseux.q z)) :
      Continuous (P W) := by
    have hc : Continuous (fun z : D ↦ W (Puiseux.q z)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ContinuousAt.comp' (f := fun t : D ↦ Puiseux.q t) (hw z) cq.continuousAt
    exact (continuous_const.add (continuous_subtype_val.smul continuous_const)).matrix_mul hc
  have unit (z : D) : IsUnit (P W₂ z) := ((hD z).2.2 z rfl).1
  obtain ⟨s, hs⟩ := evD.exists
  obtain ⟨g₀, eqn⟩ := exists_constant_change (⟨s, hs⟩ : D) (P W₁) (P W₂)
    (hp W₁ fun z ↦ (hD z).1) (hp W₂ fun z ↦ (hD z).2.1) unit
    (fun z ↦ ((hD z).2.2 z rfl).2)
  -- The same rational matrix compares both sheets z and z + 1.
  have cmp (z : ℂ) (hz : z ∈ D) :
      g₀.val * N = N * g₀.val ∧ g₀.val.map φ * W₂ (Puiseux.q z) = W₁ (Puiseux.q z) := by
    refine regular_overlap N N g₀.val sq sq _ _ z (unit ⟨z, hz⟩) ?_
    intro t ht
    have qt : Puiseux.q t = Puiseux.q z := by
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · rfl
      · rw [Set.mem_singleton_iff.mp ht, Puiseux.q_add_one]
    have htD : t ∈ D := by simpa only [D, Set.mem_ofPred_eq, qt] using hz
    have e := eqn ⟨t, htD⟩
    change (1 + t • N.map φ) * W₁ (Puiseux.q t) =
      g₀.val.map φ * ((1 + t • N.map φ) * W₂ (Puiseux.q t)) at e
    rw [qt] at e
    exact e.symm
  refine ⟨g₀, (cmp s hs).1, ?_⟩
  have tx := h.self_of_nhds.1.tendsto.comp tq
  have ty := h.self_of_nhds.2.1.tendsto.comp tq
  have tm : Tendsto (fun z : ℂ ↦ g₀.val.map φ * W₂ (Puiseux.q z)) L
      (𝓝 (g₀.val.map φ * W₂ 0)) :=
    (((continuous_const (y := g₀.val.map φ)).matrix_mul continuous_id).tendsto _).comp ty
  exact tendsto_nhds_unique_of_eventuallyEq tx tm (evD.mono fun z hz ↦ (cmp z hz).2.symm)

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} {S : AffineChart E} {z : ι → S.A}
    {f : MvPolynomial (Option τ) S.A} {P : PlaneChart S z f}
    {N : Matrix n n ℚ} {U : S.H.Pt → Matrix n n ℂ} {V : Panel 2 P.star.U.H n}

/-- Compare a specified expansion at any time-zero point with its adapted
value. The comparison respects the residue in the original coordinates. -/
theorem Boundary.compare_on_face (h : P.Boundary V N U) (x : P.Y.Pt)
    (hx : x (P.p (MvPolynomial.X none)) = 0) (B : GL n ℚ) (W : P.Y.Pt → Matrix n n ℂ)
    (h₁ : ∀ᶠ y in 𝓝 x, ContinuousAt W y ∧
      ∀ v, Puiseux.q v = y (P.p (MvPolynomial.X none)) →
        ∃ t, P.star.loc.pt (P.star.U.H.loc t) = y ∧
          B.val.map φ * (V.P t).val = (1 + v • N.map φ) * W y) :
    ∃ g : GL n ℚ, g.val * N = N * g.val ∧ W x = g.val.map φ * U (P.x.pt x) := by
  obtain ⟨C, Z, hz, h₂⟩ := h.expansion x hx
  obtain ⟨d, hd, hd'⟩ := P.time_slice x hx
  have td : Tendsto d (𝓝 0) (𝓝 x) := hd ▸ hd'.self_of_nhds.1.tendsto
  suffices ∃ g : GL n ℚ, g.val * N = N * g.val ∧
      (W ∘ d) 0 = g.val.map φ * (Z ∘ d) 0 by
    simpa only [Function.comp_apply, hd, hz] using this
  apply compare_regular h.square
  filter_upwards [hd', td.eventually h₁, td.eventually h₂] with w hw hw₁ hw₂
  refine ⟨hw₁.1.comp hw.1, hw₂.1.comp hw.1, ?_⟩
  intro v hv
  obtain ⟨u, hu, eu⟩ := hw₁.2 v (hv.trans hw.2.symm)
  obtain ⟨l, hl, el⟩ := hw₂.2 v (hv.trans hw.2.symm)
  -- The two expansions use lifts of the same punctured point.
  have e := P.star.inj (hl.trans hu.symm)
  simp only [Function.comp_apply, ← eu, ← el]
  refine ⟨(GeneralLinearGroup.map φ C).isUnit.mul (V.P l).isUnit,
    B * V.shift l u e * C⁻¹, ?_⟩
  change (GeneralLinearGroup.map φ B * V.P u).val =
    (GeneralLinearGroup.map φ (B * V.shift l u e * C⁻¹) *
      (GeneralLinearGroup.map φ C * V.P l)).val
  simp only [V.P_eq l u e, map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

/-- Restrict a regular expansion to the constant zero section. Near its centre,
each separately chosen adapted value is related to it by a rational matrix
commuting with the residue. -/
theorem Boundary.base_patches (h : P.Boundary V N U) (s : S.H.Mark) :
    ∃ W : S.H.Mark → Matrix n n ℂ, ∀ᶠ t in 𝓝 s, ContinuousAt W t ∧
      ∃ g : GL n ℚ, g.val * N = N * g.val ∧ W t = g.val.map φ * U (S.H.loc t) := by
  obtain ⟨j, hj, ht, -⟩ := P.sectionAt (fun _ => 0)
  let a (t : S.H.Mark) := j.pt (S.H.loc t)
  have ca : Continuous a := j.pt.continuous.comp S.H.loc.continuous
  have ha (t) : a t (P.p (MvPolynomial.X none)) = 0 := by
    unfold a
    rw [Hom.pt_apply, ht, map_zero]
  have proj (t) : P.x.pt (a t) = S.H.loc t := by
    change (P.x.comp j).pt (S.H.loc t) = _
    rw [hj]
    rfl
  obtain ⟨B, W, -, hW⟩ := h.expansion (a s) (ha s)
  refine ⟨W ∘ a, ?_⟩
  filter_upwards [(ca.tendsto s).eventually hW.eventually_nhds] with t h₁
  refine ⟨h₁.self_of_nhds.1.comp ca.continuousAt, ?_⟩
  simpa only [Function.comp_apply, proj] using h.compare_on_face (a t) (ha t) B W h₁

/-- Glue the local rational corrections inside the centralizer of the turn,
choosing the identity correction at the distinguished mark. -/
theorem continued_of_patches {H : Hall} {N : Matrix n n ℚ} {U : H.Pt → Matrix n n ℂ}
    (hu : ∀ x, IsUnit (U x))
    (patches : ∀ x : H.Mark, ∃ V : H.Mark → Matrix n n ℂ,
      ∀ᶠ y in 𝓝 x, ContinuousAt V y ∧ ∃ g : GL n ℚ,
        g.val * N = N * g.val ∧ V y = g.val.map (algebraMap ℚ ℂ) * U (H.loc y)) :
    Nonempty (Continued H N U) := by
  let C : Subgroup (GL n ℚ) :=
    { carrier := {g | Commute g.val N}
      one_mem' := Commute.one_left N
      mul_mem' := fun ha hb ↦ Commute.mul_left ha hb
      inv_mem' := fun ha ↦ Commute.units_inv_left ha }
  let F (y : H.Mark) : GL n ℂ := (hu (H.loc y)).unit
  have patch (x : H.Mark) : ∃ (O : Set H.Mark) (r : H.Mark → C),
      IsOpen O ∧ IsPathConnected O ∧ x ∈ O ∧
        ContinuousOn (fun y ↦ complexify (r y).val * (F y).val) O := by
    obtain ⟨V, hV⟩ := patches x
    obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.mp hV
    have chooseRow (y : H.Mark) (hy : y ∈ S) :
        ∃ g : C, V y = complexify g.val * (F y).val := by
      obtain ⟨g, hg, eq⟩ := (hS y hy).2
      exact ⟨⟨g, hg⟩, eq⟩
    choose! r hr using chooseRow
    refine ⟨pathComponentIn S x, r, hSo.pathComponentIn x, isPathConnected_pathComponentIn hxS,
      mem_pathComponentIn_self hxS, ?_⟩
    have hc : ContinuousOn V S := fun y hy ↦ (hS y hy).1.continuousWithinAt
    exact (hc.congr fun y hy ↦ (hr y hy).symm).mono pathComponentIn_subset
  choose O r hO hpath hmem hcont using patch
  have translated (a : C) (i : H.Mark) :
      ContinuousOn (fun y ↦ complexify (a * r i y).val * (F y).val) (O i) := by
    change ContinuousOn (fun y ↦ complexify (a.val * (r i y).val) * (F y).val) (O i)
    simp only [complexify_mul, mul_assoc]
    exact continuousOn_const.mul (hcont i)
  let D : OAI.AlgebraicTopology.PathDescent.LocalTrivializations (fun _ : H.Mark ↦ C) C O :=
    { isOpen := hO
      isPathConnected := hpath
      cover := fun x ↦ ⟨x, hmem x⟩
      branch := fun i x ↦ Equiv.mulRight (r i x)
      isOpen_agreement := fun i j a b ↦ by
        convert isOpen_setOf_eq ((hO i).inter (hO j)) F
          (fun y ↦ (a * r i y).val) (fun y ↦ (b * r j y).val)
          ((translated a i).mono Set.inter_subset_left)
          ((translated b j).mono Set.inter_subset_right) using 1
        ext y
        constructor
        · rintro ⟨p, q, e⟩
          exact ⟨⟨p, q⟩, congrArg Subtype.val e⟩
        · rintro ⟨⟨p, q⟩, e⟩
          exact ⟨p, q, Subtype.ext e⟩ }
  obtain ⟨g, hg, hlocal⟩ := D.exists_section H.zero (1 : C)
  let value (y : H.Mark) : GL n ℂ := GeneralLinearGroup.map (algebraMap ℚ ℂ) (g y).val * F y
  refine ⟨⟨fun y ↦ (g y).val, congrArg Subtype.val hg, ?_, value, fun _ ↦ rfl, ?_⟩⟩
  · intro y
    have comm : (g y).val.val * N = N * (g y).val.val := (g y).property
    rw [comm, Matrix.mul_assoc, (g y).val.val_inv, Matrix.mul_one]
  · change Continuous (fun y ↦ complexify (g y).val * (F y).val)
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨a, ha⟩ := hlocal x
    refine ((translated a x).congr fun y hy ↦ ?_).continuousAt ((hO x).mem_nhds (hmem x))
    rw [show g y = a * r x y from ha ⟨y, hy⟩]

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart
