import SectionConjecture.LogBound.PlaneAnchor.JoinedPlane
import SectionConjecture.LogBound.PlaneAnchor.NodeImage
import SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

/-!
# The joined plane curve as the plane model of one form

Step I.2 of piece I of input 1 (`Prefix`, #2920; C2.1–C2.16 of the plan on #2721). The chart
equation `X * H` of the joined curve (`JoinedPlane`, curve and joining line) is homogenized to a
form of degree `m + 1` in the coordinates `![y, z, x]` of `PlaneEquation`, with `z = 1` on the
chart of `H`. Its plane model `PlaneEquation.model` is the plane image of the curve and the line:
* on complex points it is the image of `Nodes.image` (`joinedForm_eval_eq_zero_iff`);
* the plane map of the curve and the line inclusion factor through it, over every extension of the
  ground field inside `ℂ` (`joinedForm_lift`).

Worker-4's smoothing (piece II) starts from the same model, with the line factor included.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory Polynomial PlaneEquation

variable {K : Type} [Field K]

/-- The coefficients of the homogenized joined equation: the coefficient of `y ^ t 0 z ^ t 1 x ^ t 2`
is the coefficient of `y ^ t 0 x ^ t 2` in `X * H`, where the outer variable of `H` is the ordinate
`y` and the inner one the abscissa `x`. -/
def joinedForm (H : K[X][X]) (d : ℕ) : Terms d → K :=
  fun t => ((X * H).coeff (t.val 0)).coeff (t.val 2)

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

local instance joinedModelFintype {F : Type} [Field F] {f : K →+* F} {C' : SchFT F}
    {b : SFT.Cart (Sp.map f) C' V} : Fintype (J.baseChange b).ι :=
  inferInstanceAs (Fintype J.ι)

private theorem terms_sum {N : ℕ} (t : Terms N) : t.1 0 + t.1 1 + t.1 2 = N := by
  have h := t.2
  rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h

private theorem sum_terms {N : ℕ} {M : Type} [AddCommMonoid M] (g : ℕ → ℕ → M)
    (hg : ∀ i j, N < i + j → g i j = 0) :
    ∑ t : Terms N, g (t.1 0) (t.1 2) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), g i j := by
  rw [← Finset.sum_product']
  refine Finset.sum_of_injOn (fun t => (t.1 0, t.1 2)) ?_ ?_ ?_ fun _ _ => rfl
  · intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    have e := terms_sum t
    have e' := terms_sum t'
    have h1 : t.1 1 = t'.1 1 := by omega
    apply Subtype.ext
    ext k
    fin_cases k
    · exact h.1
    · exact h1
    · exact h.2
  · intro t _
    have e := terms_sum t
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    constructor <;> omega
  · rintro ⟨i, j⟩ _ hn
    by_contra hne
    have hle : i + j ≤ N := by
      by_contra hlt
      exact hne (hg i j (by omega))
    refine hn ⟨⟨Finsupp.single 0 i + Finsupp.single 1 (N - i - j) + Finsupp.single 2 j, ?_⟩,
      Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    · simp only [map_add, Finsupp.degree_single]
      omega
    · simp

private theorem eval_form {N : ℕ} {A : Type} [CommRing A] (f : K →+* A) (a : Terms N → K)
    (v : Fin 3 → A) :
    MvPolynomial.eval₂ f v (form a) =
      ∑ t : Terms N, f (a t) * (v 0 ^ t.1 0 * v 1 ^ t.1 1 * v 2 ^ t.1 2) := by
  rw [form, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _,
    Fin.prod_univ_three]

private theorem chart_vanish {N : ℕ} {F G : K[X][X]} (hc : ChartDegrees N F G) (i j : ℕ)
    (h : N < i + j) : (F.coeff i).coeff j = 0 := by
  by_cases hi : i ≤ N
  · exact coeff_eq_zero_of_natDegree_lt ((hc.2.2.2.2 i hi).1.trans_lt (by omega))
  · have hF : F.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hc.2.2.1]; omega)
    rw [hF, coeff_zero]

private theorem eval_joined {A : Type} [CommRing A] (f : K →+* A) {N : ℕ} {H : K[X][X]}
    (hF : ∀ i j, N < i + j → ((X * H).coeff i).coeff j = 0) (p q r : A) :
    MvPolynomial.eval₂ f ![p, q, r] (form (joinedForm H N)) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        f (((X * H).coeff i).coeff j) * (p ^ i * q ^ (N - i - j) * r ^ j) := by
  have key := sum_terms (N := N) (fun i j => f (((X * H : K[X][X]).coeff i).coeff j) *
    (p ^ i * q ^ (N - i - j) * r ^ j)) fun i j h => by simp only [hF i j h, map_zero, zero_mul]
  rw [eval_form, ← key]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : t.1 1 = N - t.1 0 - t.1 2 := by have := terms_sum t; omega
  rw [e]
  rfl

private theorem eval_joined_chart {A : Type} [CommRing A] (f : K →+* A) {N : ℕ}
    {H G : K[X][X]} (hc : ChartDegrees N (X * H) (X * G)) (s r : A) :
    MvPolynomial.eval₂ f ![s, 1, r] (form (joinedForm H N)) =
      (X * H).eval₂ (eval₂RingHom f r) s := by
  have hdeg : (X * H).natDegree < N + 1 := by rw [hc.2.2.1]; omega
  rw [eval_joined f (chart_vanish hc), eval₂_eq_sum_range' _ hdeg]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hdi : ((X * H).coeff i).natDegree < N + 1 := by
    have := (hc.2.2.2.2 i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1
    omega
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' f hdi, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [one_pow, mul_one]
  ring

/-- In the finite chart the joined equation is the product of the ordinate
with the original curve equation after applying the chosen embedding. -/
theorem joinedForm_eval_chart {σ : K →+* ℂ} {m : ℕ} {H G : K[X][X]}
    (hc : ChartDegrees m H G) (s r : ℂ) :
    MvPolynomial.eval ![s, 1, r] (form (σ ∘ joinedForm H (m + 1))) =
      (X * H).eval₂ (eval₂RingHom σ r) s := by
  rw [← map_form, ← MvPolynomial.eval₂_eq_eval_map]
  exact eval_joined_chart σ hc.attach s r

private theorem eval_joined_infinity {A : Type} [CommRing A] (f : K →+* A) {N : ℕ}
    {H G : K[X][X]} (hc : ChartDegrees N (X * H) (X * G)) (s : A) :
    MvPolynomial.eval₂ f ![s, 0, 1] (form (joinedForm H N)) =
      (X * G).eval₂ (eval₂RingHom f 0) s := by
  have hdeg : (X * G).natDegree < N + 1 := by rw [hc.2.2.2.1]; omega
  rw [eval_joined f (chart_vanish hc), eval₂_eq_sum_range' _ hdeg]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.sum_eq_single (N - i), coe_eval₂RingHom, eval₂_at_zero, ← (hc.2.2.2.2 i hi').2,
    Nat.sub_self, pow_zero, one_pow, mul_one, mul_one]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [zero_pow (show N - i - j ≠ 0 by omega), mul_zero, zero_mul, mul_zero]
    · rw [chart_vanish hc i j (by omega), map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

private theorem eval_joined_corner {A : Type} [CommRing A] (f : K →+* A) {N : ℕ}
    {H G : K[X][X]} (hc : ChartDegrees N (X * H) (X * G)) :
    MvPolynomial.eval₂ f ![1, 0, 0] (form (joinedForm H N)) = 1 := by
  have h1 : (X * H).coeff N = 1 := by
    rw [← hc.2.2.1]
    exact hc.1.coeff_natDegree
  rw [eval_joined f (chart_vanish hc), Finset.sum_eq_single N, Finset.sum_eq_single 0]
  · simp [h1]
  · intro j _ hj
    rw [zero_pow hj, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro i hi hiN
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have : N - i - 0 ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp only [zero_pow this, mul_zero, zero_mul]
    · rw [zero_pow hj.ne', mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- On the line at infinity the joined form is `1` at the projection centre
and restricts to `y * G(y, 0)` on the chart `x = 1` after applying `σ`. -/
theorem joinedForm_at_infinity (σ : K →+* ℂ) {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G) :
    MvPolynomial.eval ![1, 0, 0] (form (σ ∘ joinedForm H (m + 1))) = 1 ∧
    ∀ y : ℂ, MvPolynomial.eval ![y, 0, 1] (form (σ ∘ joinedForm H (m + 1))) =
      ((X * G.map (evalRingHom 0)).map σ).eval y := by
  rw [← map_form]
  constructor
  · rw [MvPolynomial.eval_map, eval_joined_corner σ hc.attach]
  · intro y
    have hσ : eval₂RingHom σ 0 = σ.comp (evalRingHom 0) :=
      RingHom.ext fun p => (eval₂_at_zero σ).trans (congrArg σ (coeff_zero_eq_eval_zero p))
    rw [MvPolynomial.eval_map, eval_joined_infinity σ hc.attach, Polynomial.eval_map]
    simp only [eval₂_mul, eval₂_X, eval₂_map, hσ]

private theorem eval_joined_line {A : Type} [CommRing A] (f : K →+* A) (H : K[X][X]) (N : ℕ)
    (v : Fin 3 → A) (h0 : v 0 = 0) : MvPolynomial.eval₂ f v (form (joinedForm H N)) = 0 := by
  rw [eval_form]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases Nat.eq_zero_or_pos (t.1 0) with h | h
  · rw [show joinedForm H N t = 0 by simp [joinedForm, h], map_zero, zero_mul]
  · rw [h0, zero_pow h.ne', zero_mul, zero_mul, mul_zero]

private theorem eval_form_iff {N : ℕ} {σ : K →+* ℂ} (a : Terms N → K)
    {y : (PSpace (Fin 3)).pt ℂ} {v w : Fin 3 → ℂ} (hv : PSpace.Rep y v)
    (hw : PSpace.Rep y w) :
    MvPolynomial.eval₂ σ v (form a) = 0 ↔ MvPolynomial.eval₂ σ w (form a) = 0 := by
  have h₁ := point_iff a (Sp.pt σ) hv
  have h₂ := point_iff a (Sp.pt σ) hw
  rw [Sp.toRingHom_pt] at h₁ h₂
  exact h₁.symm.trans h₂

private theorem eval_curve {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V)
    {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (x : D.ratPt) (hx : x.val.support ∈ (J.baseChange b).movingChart (σ ∘ c)) :
    (X * H).eval₂ (eval₂RingHom σ
      (x.val.eval ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d))))
      (x.val.eval ((J.baseChange b).ordinate (σ ∘ c))) = 0 := by
  let z := x.val.support
  have hz := (Nodes.chart_iff b J c z).mpr hx
  let τ := (D.X.germOs _ z hz).comp (b.hom.app _).hom
  have base : τ.comp (axisAlgebraMap hX) = _ := Nodes.germ_base hX b z hz
  have ord : τ (axisOrdinate hP) = _ := Nodes.germ_ordinate hP b z hz
  have eq : H.eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := (hk H).mpr (dvd_refl _)
  have ev := congrArg x.val.evalOs (congrArg τ eq)
  simp only [hom_eval₂, map_zero] at ev
  erw [base, ord] at ev
  have ec : x.val.evalOs.comp (eval₂RingHom ((D.π.pt (D.X.ptOs z)).toRingHom.comp σ)
      ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d) z)) =
      eval₂RingHom σ (x.val.eval ((J.baseChange b).movingRatio (σ ∘ c) (σ ∘ d))) := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [← Scheme.Hom.spCoord_apply, ← Scheme.pt.eval_def, Scheme.Hom.eval_spCoord,
        x.property, Sp.toRingHom_pt, RingHom.id_apply]
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rfl
  erw [ec] at ev
  rw [eval₂_mul]
  exact mul_eq_zero_of_right _ ev

/-- **The complex points of the joined model.** With the chart equations `H`, `G` of a projection
of degree `m` (`HasChartEquations`), a complex point of the plane lies on the plane model of the
homogenized joined equation if and only if it is the image of a point of the curve or of the
joining line.

Proof: on the chart `z = 1` the form dehomogenizes to `X * H`; at infinity (`z = 0`, `x = 1`)
`ChartDegrees.attach` identifies it with `X * G` at `z = 0`; the point `[1 : 0 : 0]` is not on
it since `X * H` is monic of degree `m + 1` in `y`. Then `Nodes.onPlane_iff`, with the curve
points of the chart `z = 1` (`image_chart`, `chart_iff`) for the overlap. C2.1–C2.4 of #2721. -/
theorem joinedForm_eval_eq_zero_iff [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V) (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n) {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (z : Nodes.Plane) {v : Fin 3 → ℂ} (hv : PSpace.Rep (PSpace.relPt z) v) :
    MvPolynomial.eval₂ σ v (form (joinedForm H (m + 1))) = 0 ↔
      z ∈ Set.range (Nodes.image (J.baseChange_plane_generates c d b hP)) := by
  have hc' := hc.attach
  constructor
  · intro he
    by_cases h1 : v 1 = 0
    · by_cases h2 : v 2 = 0
      · exfalso
        obtain ⟨i, hi⟩ := hv.unimod.exists_isUnit
        have h0 : IsUnit (v 0) := by
          fin_cases i
          · exact hi
          · exact absurd h1 hi.ne_zero
          · exact absurd h2 hi.ne_zero
        have eq : h0.unit⁻¹ • v = ![1, 0, 0] := by
          funext j
          change (↑(h0.unit⁻¹) : ℂ) * v j = _
          rw [Units.val_inv_eq_inv_val, h0.unit_spec]
          fin_cases j <;> simp [h1, h2, h0.ne_zero]
        have hw : PSpace.Rep (PSpace.relPt z) ![1, 0, 0] := eq ▸ hv.unit_smul _
        have h3 := (eval_form_iff _ hv hw).mp he
        rw [eval_joined_corner σ hc'] at h3
        exact one_ne_zero h3
      · have hu : IsUnit (v 2) := isUnit_iff_ne_zero.mpr h2
        have eq : hu.unit⁻¹ • v = ![v 0 / v 2, 0, 1] := by
          funext j
          change (↑(hu.unit⁻¹) : ℂ) * v j = _
          rw [Units.val_inv_eq_inv_val, hu.unit_spec]
          fin_cases j <;> simp [h1, h2, div_eq_inv_mul]
        have hw : PSpace.Rep (PSpace.relPt z) ![v 0 / v 2, 0, 1] := eq ▸ hv.unit_smul _
        have he' := (eval_form_iff _ hv hw).mp he
        rw [eval_joined_infinity σ hc'] at he'
        exact (Nodes.onPlane_iff hX hP b hd hn hk hk' z).mp (Or.inr ⟨0, _, hw, he'⟩)
    · have hu : IsUnit (v 1) := isUnit_iff_ne_zero.mpr h1
      have eq : hu.unit⁻¹ • v = ![v 0 / v 1, 1, v 2 / v 1] := by
        funext j
        change (↑(hu.unit⁻¹) : ℂ) * v j = _
        rw [Units.val_inv_eq_inv_val, hu.unit_spec]
        fin_cases j <;> simp [h1, div_eq_inv_mul]
      have hw : PSpace.Rep (PSpace.relPt z) ![v 0 / v 1, 1, v 2 / v 1] := eq ▸ hv.unit_smul _
      have he' := (eval_form_iff _ hv hw).mp he
      rw [eval_joined_chart σ hc'] at he'
      exact (Nodes.onPlane_iff hX hP b hd hn hk hk' z).mp (Or.inl ⟨_, _, hw, he'⟩)
  · rintro ⟨x | y, rfl⟩
    · by_cases hx : x.val.support ∈ (J.baseChange b).movingChart (σ ∘ c)
      · have hw := Nodes.chart_rep (J.baseChange_plane_generates c d b hP) x hx
        rw [eval_form_iff _ hv hw, eval_joined_chart σ hc']
        exact eval_curve hX hP b hk x hx
      · have hx' : x.val.support ∈ (J.baseChange b).movingChart (σ ∘ d) := by
          obtain ⟨i, hi⟩ := hX.exists_isUnit (b.hom x.val.support)
          fin_cases i
          · exact (Nodes.chart_iff b J d x.val.support).mp
              ((J.planeSection_regular d).mem_unitOpen.mpr hi)
          · exact absurd ((Nodes.chart_iff b J c x.val.support).mp
              ((J.planeSection_regular c).mem_unitOpen.mpr hi)) hx
        have h0 : x.val.eval ((J.baseChange b).movingRatio (σ ∘ d) (σ ∘ c)) = 0 := by
          have hc0 : x.val.eval ((J.baseChange b).planeSection (σ ∘ c)) = 0 := by
            by_contra hne
            exact hx (((J.baseChange b).planeSection_regular (σ ∘ c)).mem_unitOpen.mpr
              ((isUnit_map_iff x.val.evalOs _).mp (isUnit_iff_ne_zero.mpr hne)))
          rw [movingRatio, map_mul, hc0, zero_mul]
        have hw : PSpace.Rep
            (PSpace.relPt ((planeMap (J.baseChange_plane_generates c d b hP)).pt x))
            ![x.val.eval ((J.baseChange b).ordinate (σ ∘ d)),
              x.val.eval ((J.baseChange b).movingRatio (σ ∘ d) (σ ∘ c)), 1] :=
          Nodes.reverse_rep (J.baseChange_plane_generates c d b hP) x hx'
        rw [h0] at hw
        have he := eval_curve (reverse_axis hX) (plane_of_axis (reverse_axis hX)) b hk' x hx'
        rw [h0] at he
        rw [eval_form_iff _ hv hw, eval_joined_infinity σ hc']
        exact he
    · have h0 : v 0 = 0 := ((PSpace.relEmb_pt_range (Fin.succEmb 2) hv).mp ⟨y, rfl⟩) 0
        (by simp [Fin.coe_succEmb, Fin.range_succ])
      exact eval_joined_line σ H (m + 1) v h0

private theorem lift_of_eval {E : Type} [Field E] {N : ℕ} (a₀ : Terms N → E) {Y : SchFT E}
    [IsReduced Y.X] (f : Y ⟶ PSpace.rel (Fin 3) (Sp E)) (ι : E →+* ℂ)
    (h : ∀ y : Y.pt (Sp.pt ι), ∃ w, PSpace.Rep (PSpace.relPt (f.pt y)) w ∧
      MvPolynomial.eval₂ ι w (form a₀) = 0) :
    ∃ g : Y ⟶ (model a₀).sft, g ≫ PSpace.relLift _ (model a₀).j = f := by
  have : IsClosedImmersion (PSpace.relLift (model a₀).sft (model a₀).j).hom := (model a₀).closed
  apply SFT.exists_lift_of_reduced
  rintro _ ⟨p, rfl⟩
  refine (Y.denseRange_geom (Sp.pt ι)).induction_on p
    ((PSpace.relLift (model a₀).sft (model a₀).j).hom.isClosedEmbedding.isClosed_range.preimage
      f.hom.continuous) fun y => ?_
  obtain ⟨w, hw, he⟩ := h y
  obtain ⟨x, hxs, hxj⟩ := (model a₀).mem_image_iff.mp
    ((point_iff a₀ (Sp.pt ι) hw).mpr (by rw [Sp.toRingHom_pt]; exact he))
  exact ⟨x.support, congrArg (fun q => q.val.support)
    (PSpace.relPt_injective (s := Sp.pt ι)
      ((PSpace.relPt_relLift _ (⟨x, hxs⟩ : (model a₀).sft.pt (Sp.pt ι))).trans hxj))⟩

/-- **The curve and the line factor through the joined model.** Over every extension `E ⊆ ℂ` of
the ground field, the plane map of the base-changed curve and the inclusion of the joining line
`y = 0` factor through the plane model of the homogenized joined equation.

Proof: the plane model is a closed subscheme of the plane and the curve and the line are reduced,
so it suffices that their points land in it (`SFT.exists_lift_of_reduced`); closed points are read
on complex points extending `E ⊆ ℂ`, where `joinedForm_eval_eq_zero_iff` applies, and the line
lies on it because the form has the factor `y`. C2.1–C2.4 of #2721. -/
theorem joinedForm_lift [Algebra K ℂ] [Smooth V.π] [IsProjective V.π]
    [IrreducibleSpace V.X] (hd : ∀ z, V.π.rdim z = 1) (hn : 0 < n) {m : ℕ} {H G : K[X][X]}
    (hc : ChartDegrees m H G)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (E : IntermediateField K ℂ) {C' : SchFT E}
    (a : SFT.Cart (Sp.map (algebraMap K E)) C' V) :
    ∃ (φ : C' ⟶ (model (algebraMap K E ∘ joinedForm H (m + 1))).sft)
      (ℓ : PSpace.rel (Fin 2) (Sp E) ⟶ (model (algebraMap K E ∘ joinedForm H (m + 1))).sft),
      φ ≫ PSpace.relLift _ (model (algebraMap K E ∘ joinedForm H (m + 1))).j =
          planeMap (J.baseChange_plane_generates c d a hP) ∧
        ℓ ≫ PSpace.relLift _ (model (algebraMap K E ∘ joinedForm H (m + 1))).j =
          PSpace.relEmb (Sp E) (Fin.succEmb 2) := by
  have : Smooth C'.π := a.smooth_π
  have : IsReduced C'.X := Smooth.isReduced C'.π
  have : IsReduced (PSpace.rel (Fin 2) (Sp E)).X :=
    Smooth.isReduced (PSpace.rel (Fin 2) (Sp E)).π
  have hcurve : ∀ y : C'.pt (Sp.pt E.val.toRingHom), ∃ w,
      PSpace.Rep (PSpace.relPt ((planeMap (J.baseChange_plane_generates c d a hP)).pt y)) w ∧
      MvPolynomial.eval₂ E.val.toRingHom w (form (algebraMap K E ∘ joinedForm H (m + 1))) =
        0 := by
    intro y
    let σ : K →+* ℂ := E.val.toRingHom.comp (algebraMap K E)
    let bD := V.cart (Sp.map σ)
    have hu : V.π.pt (a.hom.pt y.val) = Sp.pt σ :=
      (a.pt y).property.trans (by rw [Sp.map_pt, Sp.toRingHom_pt])
    obtain ⟨y', hy'⟩ : ∃ y' : (V.baseChange (Sp.map σ)).ratPt,
        bD.hom.pt y'.val = a.hom.pt y.val :=
      ⟨bD.ratEquiv.symm ⟨_, hu⟩, congrArg Subtype.val (bD.ratEquiv.apply_symm_apply ⟨_, hu⟩)⟩
    have hv := planeMap_rep (J.baseChange_plane_generates c d bD hP) y'
    have he := (joinedForm_eval_eq_zero_iff hX hP bD hd hn hc hk hk' _ hv).mpr
      ⟨Sum.inl y', rfl⟩
    have e1 : PSpace.relPt ((planeMap (J.baseChange_plane_generates c d a hP)).pt y) =
        PSpace.relPt ((planeMap hP).pt (a.pt y)) :=
      (PSpace.relPt_relCart _ _).symm.trans
        (congrArg PSpace.relPt ((J.baseChange_planeMap c d a hP).pt y))
    have e2 : PSpace.relPt ((planeMap (J.baseChange_plane_generates c d bD hP)).pt y') =
        PSpace.relPt ((planeMap hP).pt (bD.pt y')) :=
      (PSpace.relPt_relCart _ _).symm.trans
        (congrArg PSpace.relPt ((J.baseChange_planeMap c d bD hP).pt y'))
    have e3 : PSpace.relPt ((planeMap hP).pt (a.pt y)) =
        PSpace.relPt ((planeMap hP).pt (bD.pt y')) :=
      congrArg (fun q => (PSpace.relSnd (Fin 3) (Sp K)).pt ((planeMap hP).hom.pt q)) hy'.symm
    rw [← e1.trans (e3.trans e2.symm)] at hv
    refine ⟨_, hv, ?_⟩
    rw [← map_form, MvPolynomial.eval₂_map]
    exact he
  have hline : ∀ y : (PSpace.rel (Fin 2) (Sp E)).pt (Sp.pt E.val.toRingHom), ∃ w,
      PSpace.Rep (PSpace.relPt ((PSpace.relEmb (Sp E) (Fin.succEmb 2)).pt y)) w ∧
      MvPolynomial.eval₂ E.val.toRingHom w (form (algebraMap K E ∘ joinedForm H (m + 1))) =
        0 := by
    intro y
    obtain ⟨w, hw⟩ :=
      PSpace.exists_rep (PSpace.relPt ((PSpace.relEmb (Sp E) (Fin.succEmb 2)).pt y))
    refine ⟨w, hw, ?_⟩
    have h0 : w 0 = 0 := ((PSpace.relEmb_pt_range (Fin.succEmb 2) hw).mp ⟨y, rfl⟩) 0
      (by simp [Fin.coe_succEmb, Fin.range_succ])
    rw [← map_form, MvPolynomial.eval₂_map]
    exact eval_joined_line _ H (m + 1) w h0
  obtain ⟨φ, hφ⟩ := lift_of_eval _ _ _ hcurve
  obtain ⟨ℓ, hℓ⟩ := lift_of_eval _ _ _ hline
  exact ⟨φ, ℓ, hφ, hℓ⟩

open scoped DualNumber

private theorem eval_chart_dual (t : Fin 3 → ℂ[ε]) (ht : (t 1).snd = 0)
    (F : MvPolynomial (Fin 3) ℂ) :
    let E := MvPolynomial.eval₂Hom (algebraMap ℂ ℂ[ε]) t
    let e := MvPolynomial.eval fun i => (t i).fst
    (E F).fst = e F ∧
      (E F).snd = (t 0).snd * e (MvPolynomial.pderiv 0 F) +
        (t 2).snd * e (MvPolynomial.pderiv 2 F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp [TrivSqZeroExt.algebraMap_eq_inl]
  | add p q hp hq =>
    dsimp only at hp hq ⊢
    constructor
    · simp only [map_add, TrivSqZeroExt.fst_add, hp.1, hq.1]
    · simp only [map_add, TrivSqZeroExt.snd_add, hp.2, hq.2]
      ring
  | mul_X p i hp =>
    dsimp only at hp ⊢
    have hXi : MvPolynomial.eval₂Hom (algebraMap ℂ ℂ[ε]) t (MvPolynomial.X i) = t i :=
      MvPolynomial.eval₂_X _ _ _
    rw [map_mul, hXi, TrivSqZeroExt.fst_mul, DualNumber.snd_mul, hp.1, hp.2]
    constructor
    · simp only [map_mul, MvPolynomial.eval_X]
    · simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X, ht] <;> ring

/-- At a critical zero on the affine chart, the joined equation vanishes on every
first-order variation of the two affine coordinates. -/
theorem joinedForm_jet {σ : K →+* ℂ} {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G)
    (x y : ℂ)
    (h0 : MvPolynomial.eval ![y, 1, x] (form (σ ∘ joinedForm H (m + 1))) = 0)
    (h1 : MvPolynomial.eval ![y, 1, x]
      (MvPolynomial.pderiv 0 (form (σ ∘ joinedForm H (m + 1)))) = 0)
    (h2 : MvPolynomial.eval ![y, 1, x]
      (MvPolynomial.pderiv 2 (form (σ ∘ joinedForm H (m + 1)))) = 0)
    (u v : ℂ) :
    (X * H).eval₂ (eval₂RingHom ((algebraMap ℂ ℂ[ε]).comp σ) (⟨x, u⟩ : ℂ[ε]))
      (⟨y, v⟩ : ℂ[ε]) = 0 := by
  let t : Fin 3 → ℂ[ε] := ![⟨y, v⟩, 1, ⟨x, u⟩]
  have e : (fun i => (t i).fst) = ![y, 1, x] := by
    funext i
    fin_cases i <;> rfl
  have he := eval_chart_dual t rfl (form (σ ∘ joinedForm H (m + 1)))
  dsimp only at he
  rw [e, h0, h1, h2, mul_zero, mul_zero, add_zero] at he
  calc
    _ = MvPolynomial.eval₂ ((algebraMap ℂ ℂ[ε]).comp σ) t (form (joinedForm H (m + 1))) :=
      (eval_joined_chart _ hc.attach _ _).symm
    _ = MvPolynomial.eval₂ (algebraMap ℂ ℂ[ε]) t (form (σ ∘ joinedForm H (m + 1))) := by
      rw [← MvPolynomial.eval₂_map, map_form]
    _ = 0 := TrivSqZeroExt.ext he.1 he.2

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
