import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.JoinedModel
import SectionConjecture.LogBound.PlaneAnchor.NodeDirections
import SectionConjecture.LogBound.PlaneAnchor.NodeSplit
import SectionConjecture.LogBound.PlaneAnchor.NodeVertical
import SectionConjecture.LogBound.PlaneAnchor.OrdinaryChart
import SectionConjecture.LogBound.PlaneAnchor.NodalForm

/-!
# The joined plane curve is nodal

Step I.2 of piece I of input 1 (`Prefix`, #2920), for piece II: the homogenized joined equation
`joinedForm H (m + 1)` (curve and joining line, `JoinedModel.lean`) has exactly the labelled
nodes `Nodes.node` as its singular points in the chart `z = 1`. These are ordinary double points
with neither tangent vertical, in the sense of `PlaneEquation.NodalForm`. The degree is at least
three. Coordinates are `![y, z, x]` as in `PlaneEquation`: the ordinate `y` has index 0, the
chart coordinate `z` index 1, and the abscissa `x` index 2.

The inputs are the conditions on the generic projection from `field_configuration`, all on the
complex curve: `RowSelection.Tests` (immersion on the chart, distinct slopes at double values,
no triple values; `unit` and `separate` on the joining divisor) and `RowSelection.Vertical`
(`denominator`, `centre`, `poles`, `morse`, `Separated`). Further inputs are the chart equations
`ChartDegrees` and the kernels `hk`, `hk'` of `HasChartEquations`. These are the hypotheses of
`joinedForm_eval_eq_zero_iff`.

The text chooses the curve before shrinking (trperiod 1098–1102, trmark 95–107). The plane
model and its nodes are C2.1–C2.16 of the plan on #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection

open AlgebraicGeometry CategoryTheory Polynomial PlaneEquation

variable {K : Type} [Field K]

/-- **The joined form is monic in the ordinate.** The coefficient of `y ^ (m + 1)` is
`(H.coeff m).coeff 0 = 1`.

Proof: at `![1, 0, 0]` only the term `t = (m + 1, 0, 0)` survives (`form`, `Terms`), and `H` is
monic of degree `m` in `y` (`ChartDegrees`). -/
theorem joinedForm_monic {σ : K →+* ℂ} {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G) :
    MvPolynomial.eval ![1, 0, 0] (form (σ ∘ joinedForm H (m + 1))) = 1 := by
  exact (joinedForm_at_infinity σ hc).1

/-- **Simple intersection with the line at infinity `z = 0`.** On `z = 0`, `x = 1`, the joined
form is `y * G(y, 0)` (mapped by `σ`), so its zeros there are simple roots in `y`.

Proof: at `![y, 0, 1]` only the terms with `t 1 = 0` survive. By `ChartDegrees`,
`(H.coeff i).coeff (m - i) = (G.coeff i).coeff 0`, so the value is
`((X * G.map (evalRingHom 0)).map σ).eval y`. The `y`-derivative `pderiv 0` at the same point
is the derivative of this polynomial, and `hs` is preserved by `Polynomial.Separable.map`.
`axis_separable` supplies `hs` from `Vertical`. -/
theorem joinedForm_infinity {σ : K →+* ℂ} {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G)
    (hs : (X * G.map (evalRingHom 0)).Separable) (y : ℂ)
    (hy : MvPolynomial.eval ![y, 0, 1] (form (σ ∘ joinedForm H (m + 1))) = 0) :
    MvPolynomial.eval ![y, 0, 1] (MvPolynomial.pderiv 0 (form (σ ∘ joinedForm H (m + 1)))) ≠ 0 := by
  exact simple_infinity_of_separable _ _ (hs.map (f := σ)) (joinedForm_at_infinity σ hc).2 y hy

variable {V : SchFT K} {P Q : V.ratPt} {n : ℕ}
    {J : JoiningSection V P Q n} [Fintype J.ι] {c d : (Fin n → J.ι) → K}
    (hX : (J.L ^ n).Generates (J.axisPair c d))
    (hP : (J.L ^ n).Generates (J.planeTriple c d))

local instance joinedNodalFintype {F : Type} [Field F] {f : K →+* F} {C' : SchFT F}
    {b : SFT.Cart (Sp.map f) C' V} : Fintype (J.baseChange b).ι :=
  inferInstanceAs (Fintype J.ι)

private theorem root_of_join {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d)) {H : K[X][X]}
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (j : Nodes.Join (J.baseChange b)) :
    ((H.coeff 0).map σ).IsRoot
      (Nodes.coords (J.baseChange_plane_generates c d b hP) (.inl j) 0) := by
  let y := b.ratEquiv j.val
  have hc : y.val.eval (J.planeSection c) ≠ 0 := by
    rw [J.baseChange_planeSection_eval c b j.val]
    exact T.unit _ j.property
  have mem : y.val.support ∈ J.axisOpen c :=
    (J.planeSection_regular c).mem_unitOpen.mpr
      ((isUnit_map_iff y.val.evalOs _).mp (isUnit_iff_ne_zero.mpr hc))
  let v := y.val.evalOs.comp (V.X.germOs _ y.val.support mem)
  have hz : v (axisOrdinate hP) = 0 := by
    rw [RingHom.comp_apply, germ_axisOrdinate, map_mul]
    exact mul_eq_zero_of_left ((J.baseChange_coord_eval b j.val).symm.trans j.property) _
  let r := Nodes.coords (J.baseChange_plane_generates c d b hP) (.inl j) 0
  have hm : v.comp (axisAlgebraMap hX) = eval₂RingHom σ r := by
    apply Polynomial.ringHom_ext
    · intro t
      simp only [RingHom.comp_apply, axisAlgebraMap_C, coe_eval₂RingHom, eval₂_C]
      exact chart_constant y mem t
    · simp only [RingHom.comp_apply, v, germ_axisAlgebraMap_X, map_mul, coe_eval₂RingHom, eval₂_X]
      change y.val.eval (J.planeSection d) * y.val.eval (V.X.rinv (J.planeSection c)) =
        j.val.val.eval ((J.baseChange b).planeSection (σ ∘ d)) /
          j.val.val.eval ((J.baseChange b).planeSection (σ ∘ c))
      rw [Scheme.pt.eval_rinv, div_eq_mul_inv, J.baseChange_planeSection_eval d b j.val,
        J.baseChange_planeSection_eval c b j.val, planeSection_eval, planeSection_eval]
      rfl
  have he : H.eval₂ (axisAlgebraMap hX) (axisOrdinate hP) = 0 := (hk H).mpr dvd_rfl
  have ev := congrArg v he
  rw [hom_eval₂, hm, hz, eval₂_at_zero, map_zero v] at ev
  rw [IsRoot.def, eval_map]
  exact ev

/-- **The degree of the projection is at least two**, so the joined form has degree at least
three.

Proof (worker-4): the constant coefficient `H.coeff 0 : K[X]` (in the ordinate) has
`natDegree ≤ m` by `ChartDegrees`. Its roots are the abscissas of the points of the image on the
joining line `y = 0`. The images of `P` and `Q` are two such points (`J.left`, `J.right`,
`joinedForm_eval_eq_zero_iff`), with distinct abscissas by `Tests.separate` (or
`Nodes.distinct_marks`). And `H.coeff 0 ≠ 0`: otherwise the whole joining line lies in the image,
contradicting the finiteness of the joining divisor (`RowSelection.finite_zero`). So
`H.coeff 0` has two distinct roots and `2 ≤ m`. Alternatively, the plane map is birational
onto its image (`Tests`), so `m` is the degree of `J.L ^ n`, which is at least `n`. -/
theorem two_le_chartDegree [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V) (hd : ∀ z, V.π.rdim z = 1)
    (hn : 7 ≤ n) (hne : P ≠ Q)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G) (hc' : ChartDegrees m G H)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f) :
    2 ≤ m := by
  classical
  -- The opposite fibre has no second factor X, so the top abscissa coefficient survives.
  have h0 : H.coeff 0 ≠ 0 := by
    intro he
    have hs := (axis_separable hX b hd (by omega) Vt hc'.1 hk').1
    apply not_isUnit_X (hs.isCoprime.isUnit_of_dvd (X_dvd_iff.mpr ?_))
    rw [coeff_map, coe_evalRingHom, ← coeff_zero_eq_eval_zero,
      ← (hc.2.2.2.2 0 (Nat.zero_le m)).2, he, coeff_zero]
  let g := J.baseChange_plane_generates c d b hP
  obtain ⟨x, y, _, _, hxy⟩ :=
    Nodes.distinct_marks g T (fun e => hne (pointOver_injective b e))
  let f := (H.coeff 0).map σ
  have root (j : Nodes.Join (J.baseChange b)) :
      Nodes.coords g (.inl j) 0 ∈ f.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots (Polynomial.map_ne_zero h0)).mpr
      (root_of_join hX hP b T hk j))
  have hcard : 1 < f.roots.toFinset.card :=
    Finset.one_lt_card.mpr ⟨_, root x, _, root y, fun e =>
      hxy (congrArg (Nodes.node g) (Nodes.abscissa_injective g T Vt e))⟩
  exact le_trans hcard (f.roots.toFinset_card_le.trans ((card_roots' f).trans
    (natDegree_map_le.trans (by simpa using (hc.2.2.2.2 0 (Nat.zero_le m)).1))))

/-- **The labelled nodes are ordinary, with neither tangent vertical.** At a homogeneous
representative `w` of the node `Nodes.node g l` of a label (an attachment of the curve to the
joining line `y = 0`, or a double value of the curve), the joined form has a critical zero,
`∂²/∂y² ≠ 0`, and nonsingular Hessian in `y, x` (`ordinaryAt`).

Proof: all labels lie in the chart `z = 1` (`Nodes.coords_rep`, `Nodes.finite_coord`). Write
`f(y, x) = y * h(y, x)` for the dehomogenized form, with `h` the equation `H` of the curve image
(`hk`, `joinedForm_eval_eq_zero_iff`).
* **Double value:** the two preimages give two smooth branches of `h = 0`. Their slopes are
  finite, because the abscissa `x` is unramified at both preimages (`Vertical.Separated` at
  `atNode`). They are distinct by `Tests.away` (`AffineTests.double`). Each branch is a local
  ring with a root of `H` tangent to `y = slope * x` (branch through the local ring of the curve
  at the preimage). `SplitAt.of_branches` (BranchJet.lean) then gives `SplitAt`, and
  `SplitAt.critical` / `SplitAt.transverse` give the conditions of `ordinaryAt`.
* **Attachment:** the branches are the joining line `y = 0` and the curve. The curve branch is
  smooth and unramified for `x` (`Separated`). It is not tangent to the line, since `J.coord`
  vanishes simply on the joining divisor. The other preimages are excluded by `eq_of_joining`.
  Again `SplitAt.of_branches` applies, with one branch the line (see its docstring).

Hypotheses as in `joinedForm_eval_eq_zero_iff`, with `Tests` and `Vertical` at `σ`. -/
theorem joinedForm_ordinary [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V) (hd : ∀ z, V.π.rdim z = 1)
    (hn : 0 < n)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G) (hc' : ChartDegrees m G H)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (l : Nodes.Label (J.baseChange_plane_generates c d b hP)) {w : Fin 3 → ℂ}
    (hw : PSpace.Rep (PSpace.relPt (Nodes.node (J.baseChange_plane_generates c d b hP) l)) w) :
    ordinaryAt (form (σ ∘ joinedForm H (m + 1))) w := by
  let g := J.baseChange_plane_generates c d b hP
  let p := (Nodes.coords g l 0, Nodes.coords g l 1)
  have hv := Nodes.joined_vertical_double hX hP b hd hn T Vt hc.1 hk l
  have split := Nodes.joinedChart_splitAt hX hP b hd T Vt hk l hv
  obtain ⟨u, rfl⟩ := (Nodes.coords_rep g T Vt l).exists_unit_smul hw
  refine ordinaryAt_of_splitAt _ p u ?_
  have eq : (fun z : ℂ × ℂ =>
      MvPolynomial.eval ![z.2, 1, z.1] (form (σ ∘ joinedForm H (m + 1)))) =
      fun z => (X * H).eval₂ (eval₂RingHom σ z.1) z.2 :=
    funext fun _ => joinedForm_eval_chart hc _ _
  rw [eq]
  exact split

/-- **No other singular points in the chart `z = 1`.** A zero of the joined form in the chart
`z = 1` where both affine partial derivatives vanish is a labelled node.

Proof: write `f = y * h` as in `joinedForm_ordinary`. On `y = 0` the conditions give
`h(0, x) = 0`. So the point is on the curve image and on the joining line, i.e. the image of a
point of the joining divisor (`Nodes.onPlane_iff`, `joinedForm_eval_eq_zero_iff`), an attachment
label. Off `y = 0` the point is a singular point of `h = 0`, in the chart of `Tests.away`. A
point with a single preimage is smooth: the map is an immersion there (`AffineTests.tangent`)
and birational (`hk`), so `h` vanishes to first order along the one branch. Hence the point has
two preimages, a double value, and three are excluded by `AffineTests.triple`. -/
theorem joinedForm_off [Smooth V.π] [IsProjective V.π] [IrreducibleSpace V.X]
    {D : SchFT ℂ} {σ : K →+* ℂ} (b : SFT.Cart (Sp.map σ) D V) (hd : ∀ z, V.π.rdim z = 1)
    (hn : 0 < n)
    (T : RowSelection.Tests (J.baseChange b) (σ ∘ c) (σ ∘ d))
    (Vt : RowSelection.Vertical (J.baseChange b) (σ ∘ c) (σ ∘ d))
    {m : ℕ} {H G : K[X][X]} (hc : ChartDegrees m H G) (hc' : ChartDegrees m G H)
    (hk : let := (axisAlgebraMap hX).toAlgebra
          ∀ f, aeval (axisOrdinate hP) f = 0 ↔ H ∣ f)
    (hk' : let := (axisAlgebraMap (reverse_axis hX)).toAlgebra
           ∀ f, aeval (axisOrdinate (plane_of_axis (reverse_axis hX))) f = 0 ↔ G ∣ f)
    (x y : ℂ)
    (h0 : MvPolynomial.eval ![y, 1, x] (form (σ ∘ joinedForm H (m + 1))) = 0)
    (h1 : MvPolynomial.eval ![y, 1, x]
      (MvPolynomial.pderiv 0 (form (σ ∘ joinedForm H (m + 1)))) = 0)
    (h2 : MvPolynomial.eval ![y, 1, x]
      (MvPolynomial.pderiv 2 (form (σ ∘ joinedForm H (m + 1)))) = 0) :
    ∃ l, PSpace.Rep (PSpace.relPt (Nodes.node (J.baseChange_plane_generates c d b hP) l))
      ![y, 1, x] := by
  exact Nodes.labelled_of_directions hX hP b hd hn T hk x y
    (joinedForm_jet (σ := σ) hc x y h0 h1 h2)

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
