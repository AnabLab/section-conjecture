import SectionConjecture.PartI.SplitNear.AlgebraPoints
import SectionConjecture.PartI.SplitNear.FormalBall
import SectionConjecture.PartI.SplitNear.LocalDivision

/-!
# Points over the disk (#1821)

Draft §4, `splitlocal.tex` l.252–266: the point `x(t)` of the model `𝒳` over the disk
`R = O_E[[w]]`, the division of `ι(x(t)) − ι(x')` by `p^b`, and the resulting points of `X` and
`J` over a `k`-algebra `D` receiving `R`, such as the disk algebra `R[1/p]`.

* `SplitLocal.exists_disk_curve`: a morphism `Spec R → 𝒳` through two points of `𝒳(O_E)` whose
  Abel images are congruent modulo `p^{b+s+1}`: it is the first at `w = p^s` and the second
  wherever `p^{b+1} w = 0`.
* `SplitLocal.exists_disk_curvePoint`: the point of `X(D)` of a morphism `Spec R → 𝒳`, its Abel
  value, and its values along evaluations `D → ℂ_p`.
* `SplitLocal.algebraPoint_map_abelValue`: the Abel value over `D` of a point of `X(E)`, through
  its extension to `O_E`.
* `SplitLocal.genericPoint_map_restrictScalars`,
  `SplitLocal.reductionMod_map_restrictScalars_eq_zero`: values along evaluations `D → ℂ_p` of
  points of `A(D)` coming from `𝒜(R)`.
* `SplitLocal.exists_disk_pow_smul`: division by `p^b` over `D` of a point of `𝒜(R)` that
  vanishes wherever `p^{b+1} w = 0`, with values in the `p`-ball along evaluations.
* `SplitLocal.exists_disk_curvePoint_of_reductionMod_eq`: the disk `x_D` of curve points
  through two congruent points, and the difference of Abel images.
* `SplitLocal.exists_disk_points`: the points `x_D ∈ X(D)` and `u_D ∈ J(D)` of the division
  model, with their values along evaluations `e₀, e₁ : D → ℂ_p` at `w = 0` and `w = p^s`.
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LocalCover CpExt
open scoped MonObj CategoryTheory.Obj

/-- If an injective additive map `φ` has `φ x - φ y = n • φ w`, then `x = y + n • w`. -/
theorem eq_add_nsmul_of_injective {G H : Type*} [AddCommGroup G] [AddCommGroup H] {φ : G →+ H}
    (hφ : Function.Injective φ) {x y w : G} {n : ℕ} (h : φ x - φ y = n • φ w) :
    x = y + n • w :=
  hφ (by rw [map_add, map_nsmul, ← h, add_sub_cancel])

section Inclusion

variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

/-- A point over `K ⊆ L ⊆ Ω` has the same restriction to `Ω` through `L` as through `K`. -/
theorem specMap_val_comp_specMap_inclusion {K L : IntermediateField k Ω} (h : K ≤ L)
    {Z : Over (Spec (.of k))} (x : SAV.spec k K ⟶ Z) :
    SAV.specMap L.val ≫ SAV.specMap (IntermediateField.inclusion h) ≫ x =
      SAV.specMap K.val ≫ x := by
  rw [← Category.assoc, ← SAV.specMap_comp,
    show L.val.comp (IntermediateField.inclusion h) = K.val from AlgHom.ext fun _ => rfl]

/-- The value along `e : D → Ω` of `u + W`, for a point `u` over `K ⊆ E` and `W` over an
`E`-algebra `D`. -/
theorem map_restrictScalars_map_inclusion_add {A : SAV.AbVar k} {K E : IntermediateField k Ω}
    (h : K ≤ E) {D : Type} [CommRing D] [Algebra E D] [Algebra k D] [IsScalarTower k E D]
    (e : D →ₐ[E] Ω) (u : A.Point K) (W : A.Point D) :
    A.map (e.restrictScalars k)
        (A.map (IsScalarTower.toAlgHom k E D) (A.map (IntermediateField.inclusion h) u) + W) =
      A.map K.val u + A.map (e.restrictScalars k) W := by
  rw [map_add, ← SAV.AbVar.map_comp, ← SAV.AbVar.map_comp,
    show ((e.restrictScalars k).comp (IsScalarTower.toAlgHom k E D)).comp
      (IntermediateField.inclusion h) = K.val from AlgHom.ext fun t => e.commutes _]

end Inclusion

/-- The point `ι ∘ δ` of `𝒜` of a morphism `δ : Spec S → 𝒳` over `O`. -/
theorem exists_pointOf_toMul_left_eq {k : Type} [Field k] {X : SmoothProjCurve k}
    (𝒥 : X.AbelJacobiSystem) (z : X.Point k) {O : ValuationSubring k} (𝒢 : GoodModels 𝒥 z O)
    {S : Type} [CommRing S] {f : O →+* S} (δ : Spec (.of S) ⟶ 𝒢.curve.sch.left)
    (hδ : δ ≫ 𝒢.curve.sch.hom = Spec.map (CommRingCat.ofHom f)) :
    ∃ P : 𝒢.jac.PointOf f, (Additive.toMul P).left = δ ≫ 𝒢.abel.left :=
  ⟨Additive.ofMul (Over.homMk δ hδ ≫ 𝒢.abel), rfl⟩

section Disk

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {E : IntermediateField k ℂ_[p]} {D : Type} [CommRing D] [Algebra E D] [Algebra k D]
  [IsScalarTower k E D]

/-- A ring map `i : O_E[[w]] → D` that is `O_E → E → D` on constants lies over `O → k → D`. -/
theorem comp_C_comp_integralMap {i : PowerSeries (intSubring p E) →+* D}
    (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t) :
    i.comp (PowerSeries.C.comp (integralMap (comap_intSubring p E))) =
      (algebraMap k D).comp (algebraMap (placeSubring p (algebraMap k ℂ_[p])) k) := by
  ext o
  simp only [RingHom.comp_apply, hi, IsScalarTower.algebraMap_apply k E D]
  rfl

omit [Algebra k D] [IsScalarTower k E D] in
/-- The evaluation `O_E[[w]] → O_{ℂ_p}` of an `E`-algebra map `e : D → ℂ_p` lies over
`O → O_{ℂ_p}`. -/
theorem evalInt_comp_C_comp_integralMap {i : PowerSeries (intSubring p E) →+* D}
    (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t) (e : D →ₐ[E] ℂ_[p])
    (he : ∀ r, ‖e (i r)‖ ≤ 1) :
    (evalInt p i e he).comp (PowerSeries.C.comp (integralMap (comap_intSubring p E))) =
      integralMap (comap_padicComplexInt (k := k) p) := by
  ext o
  change e (i (PowerSeries.C (integralMap (comap_intSubring p E) o))) = _
  rw [hi, AlgHom.commutes]
  rfl

omit [Algebra E D] [Algebra k D] [IsScalarTower k E D] in
/-- The quotients `O_E[[w]] / p^{a+1}` are local rings. -/
theorem isLocalRing_powerSeries_intSubring_quotient (E : IntermediateField k ℂ_[p]) (a : ℕ) :
    IsLocalRing (PowerSeries (intSubring p E) ⧸
      Ideal.span {(p : PowerSeries (intSubring p E)) ^ (a + 1)}) := by
  let ψ := (intSubringReduction p E a).comp (PowerSeries.constantCoeff (R := intSubring p E))
  have : Nontrivial (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (a + 1)}) :=
    (isLocalRing_padicComplexInt_mod p (natCast_mem_maximalIdeal p) a).toNontrivial
  have hle : Ideal.span {(p : PowerSeries (intSubring p E)) ^ (a + 1)} ≤ RingHom.ker ψ := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, RingHom.comp_apply, map_pow,
      map_natCast, ← RingHom.mem_ker, ker_intSubringReduction]
    exact Ideal.subset_span rfl
  have : Nontrivial (PowerSeries (intSubring p E) ⧸
      Ideal.span {(p : PowerSeries (intSubring p E)) ^ (a + 1)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (RingHom.ker_ne_top ψ) hle)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

/-- **The value of a point over `D` along an evaluation.** Let `W ∈ A(D)` have image `i(Z)` in
`𝒜(D)` for a point `Z ∈ 𝒜(O_E[[w]])`. Along an `E`-algebra map `e : D → ℂ_p` taking `O_E[[w]]`
into `O_{ℂ_p}`, the value of `W` is the generic point of the value of `Z` along
`e ∘ i : O_E[[w]] → O_{ℂ_p}`. -/
theorem genericPoint_map_restrictScalars {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (e : D →ₐ[E] ℂ_[p]) (he : ∀ r, ‖e (i r)‖ ≤ 1)
    (Z : 𝒜.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E)))) (W : A.Point D)
    (hW : 𝒜.algebraPoint D W = 𝒜.pointMap i (comp_C_comp_integralMap p hi) Z) :
    𝒜.genericPoint (A.map (e.restrictScalars k) W) =
      𝒜.restrictGeneric (comap_padicComplexInt p)
        (𝒜.pointMap (evalInt p i e he) (evalInt_comp_C_comp_integralMap p hi e he) Z) := by
  rw [← SAV.AbVar.GoodModel.algebraPoint_eq_genericPoint, SAV.AbVar.GoodModel.algebraPoint_map,
    hW, pointMap_pointMap, SAV.AbVar.GoodModel.restrictGeneric, pointMap_pointMap]
  exact pointMap_congr 𝒜 (RingHom.ext fun _ => rfl) _ _ Z

/-- **A point over `D` coming from the `p`-ball over the disk has values in the `p`-ball.** Let
`W ∈ A(D)` have image `i(Z)` in `𝒜(D)` for `Z ∈ 𝒜(O_E[[w]])` with `Z ≡ 0` modulo `p`. Along every
`E`-algebra map `e : D → ℂ_p` taking `O_E[[w]]` into `O_{ℂ_p}`, the value of `W` is `0` modulo
`p` on `𝒜`: it comes from the value of `Z` along `e ∘ i : O_E[[w]] → O_{ℂ_p}`
(`genericPoint_map_restrictScalars`). -/
theorem reductionMod_map_restrictScalars_eq_zero {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (e : D →ₐ[E] ℂ_[p]) (he : ∀ r, ‖e (i r)‖ ≤ 1)
    (Z : 𝒜.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E)))) (W : A.Point D)
    (hW : 𝒜.algebraPoint D W = 𝒜.pointMap i (comp_C_comp_integralMap p hi) Z)
    (hZ : 𝒜.pointMap (Ideal.Quotient.mk
      (Ideal.span {(p : PowerSeries (intSubring p E)) ^ 1})) rfl Z = 0) :
    𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
      (A.map (e.restrictScalars k) W) = 0 := by
  have hev := evalInt_comp_C_comp_integralMap p hi e he
  let I := Ideal.span {(p : PadicComplexInt p)}
  let IR := Ideal.span {(p : PowerSeries (intSubring p E)) ^ 1}
  let ψ : PowerSeries (intSubring p E) ⧸ IR →+* PadicComplexInt p ⧸ I :=
    Ideal.Quotient.lift IR ((Ideal.Quotient.mk I).comp (evalInt p i e he)) fun r hr => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hr
      rw [RingHom.comp_apply, map_mul, map_pow, map_natCast, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.mpr (dvd_pow_self _ one_ne_zero))
  have hψ : ψ.comp (Ideal.Quotient.mk IR) = (Ideal.Quotient.mk I).comp (evalInt p i e he) :=
    Ideal.Quotient.lift_comp_mk _ _ _
  have hψ' : ψ.comp ((Ideal.Quotient.mk IR).comp
      (PowerSeries.C.comp (integralMap (comap_intSubring p E)))) =
      (Ideal.Quotient.mk I).comp (integralMap (comap_padicComplexInt p)) := by
    rw [← RingHom.comp_assoc, hψ, RingHom.comp_assoc, hev]
  have hsymm : (𝒜.integralPointEquiv (comap_padicComplexInt p)).symm
      (𝒜.restrictGeneric (comap_padicComplexInt p) (𝒜.pointMap (evalInt p i e he) hev Z)) =
      𝒜.pointMap (evalInt p i e he) hev Z :=
    AddEquiv.symm_apply_apply _ _
  change 𝒜.pointMap (Ideal.Quotient.mk I) rfl
    ((𝒜.integralPointEquiv (comap_padicComplexInt p)).symm (𝒜.genericPoint _)) = 0
  rw [genericPoint_map_restrictScalars p 𝒜 hi e he Z W hW, hsymm, pointMap_pointMap,
    𝒜.pointMap_congr' hψ.symm, ← pointMap_pointMap 𝒜 (Ideal.Quotient.mk IR) ψ rfl hψ', hZ,
    map_zero]

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **Division by `p^b` over a `k`-algebra receiving the disk** (draft §4, `splitlocal.tex`
l.262–266). Let `p` be odd, `i : O_E[[w]] → D` be `O_E → E → D` on constants, and
`Y ∈ 𝒜(O_E[[w]])` vanish along every ring map that kills `p^{b+1} w`. There is `W ∈ A(D)` with
`[p^b] W = i(Y)` in `𝒜(D)` such that, along every `E`-algebra map `e : D → ℂ_p` taking
`O_E[[w]]` into `O_{ℂ_p}`, the value of `W` lies in the `p`-ball, and is `0` if `e(w) = 0`.

Proof: `Y` vanishes modulo `p^{b+1}`, so `Y = [p^b] v` with `v ≡ 0` modulo `p`
(`exists_pow_smul_eq_of_pointMap_eq_zero`); take `W` with image `i(v)` in `𝒜(D)`
(`GoodModel.bijective_algebraPoint`). The value of `W` at `e` comes from the value of `v` along
`e ∘ i : O_E[[w]] → O_{ℂ_p}`, so it is `0` modulo `p`. If `e(w) = 0`, its `p^b` multiple comes
from the value of `Y`, which is `0`, and the `p`-ball has no `p`-power torsion
(`eq_zero_of_pow_smul_eq_zero`). -/
theorem exists_disk_pow_smul (hp : p ≠ 2) {A : SAV.AbVar k}
    (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p]))) (hE : FiniteDimensional k E)
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (b : ℕ) (Y : 𝒜.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E))))
    (hY : ∀ {T : Type} [CommRing T] (ε : PowerSeries (intSubring p E) →+* T),
      ε (PowerSeries.C ((p : intSubring p E) ^ (b + 1))) * ε PowerSeries.X = 0 →
        𝒜.pointMap ε rfl Y = 0) :
    ∃ W : A.Point D,
      p ^ b • 𝒜.algebraPoint D W = 𝒜.pointMap i (comp_C_comp_integralMap p hi) Y ∧
      ∀ e : D →ₐ[E] ℂ_[p], (∀ r, ‖e (i r)‖ ≤ 1) →
        𝒜.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
            (A.map (e.restrictScalars k) W) = 0 ∧
          (e (i PowerSeries.X) = 0 → A.map (e.restrictScalars k) W = 0) := by
  have hEc : IsClosed (E : Set ℂ_[p]) := by
    let V : Submodule ℚ_[p] ℂ_[p] := E.toSubalgebra.toSubmodule.restrictScalars ℚ_[p]
    let : FiniteDimensional ℚ_[p] E := Module.Finite.trans (R := ℚ_[p]) (A := k) (M := E)
    let : FiniteDimensional ℚ_[p] V := inferInstanceAs (FiniteDimensional ℚ_[p] E)
    exact V.closed_of_finiteDimensional
  have hpO : (p : intSubring p E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpR : (p : PowerSeries (intSubring p E)) ≠ 0 := fun h => hpO (by
    simpa using congrArg PowerSeries.constantCoeff h)
  have hY1 : 𝒜.pointMap (Ideal.Quotient.mk
      (Ideal.span {(p : PowerSeries (intSubring p E)) ^ (b + 1)})) rfl Y = 0 := by
    refine hY _ ?_
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by
      rw [Set.mem_singleton_iff, map_pow, map_natCast])), zero_mul]
  obtain ⟨v, hv1, hvY⟩ := exists_pow_smul_eq_of_pointMap_eq_zero 𝒜 p hpR
    ((Fact.out : p.Prime).odd_of_ne_two hp) (isAdicComplete_powerSeries_intSubring p E hEc)
    (isLocalRing_powerSeries_intSubring_quotient p E) b hY1
  obtain ⟨W, hW⟩ := (𝒜.bijective_algebraPoint D).2
    (𝒜.pointMap i (comp_C_comp_integralMap p hi) v)
  have hred (e : D →ₐ[E] ℂ_[p]) (he : ∀ r, ‖e (i r)‖ ≤ 1) :=
    reductionMod_map_restrictScalars_eq_zero p 𝒜 hi e he v W hW hv1
  refine ⟨W, by rw [hW, ← map_nsmul, hvY], fun e he => ⟨hred e he, fun hX => ?_⟩⟩
  -- if `e(w) = 0`, the value at `e` is `p^b`-torsion in the `p`-ball
  refine eq_zero_of_pow_smul_eq_zero p hp 𝒜 (hred e he) (b := b) ?_
  have hY0 : ∀ {g : placeSubring p (algebraMap k ℂ_[p]) →+* PadicComplexInt p}
      (hg : (evalInt p i e he).comp (PowerSeries.C.comp (integralMap (comap_intSubring p E))) =
        g), 𝒜.pointMap (evalInt p i e he) hg Y = 0 := by
    rintro g rfl
    refine hY _ ?_
    rw [show evalInt p i e he PowerSeries.X = 0 from Subtype.ext hX, mul_zero]
  apply 𝒜.bijective_genericPoint.1
  rw [← map_nsmul, genericPoint_map_restrictScalars p 𝒜 hi e he Y (p ^ b • W)
    (by rw [map_nsmul, hW, ← map_nsmul, hvY]), hY0, map_zero, map_zero]

end Disk

section Curve

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)
  {E : IntermediateField k ℂ_[p]} {D : Type} [CommRing D] [Algebra E D] [Algebra k D]
  [IsScalarTower k E D]

/-- **The point of `X` of a morphism from the disk** (draft §4, `splitlocal.tex` l.255). Let
`i : O_E[[w]] → D` be `O_E → E → D` on constants, for a `k`-algebra `D`, let
`δ : Spec O_E[[w]] → 𝒳` lie over `O`, and let `P ∈ 𝒜(O_E[[w]])` be `ι ∘ δ`. There is
`x_D ∈ X(D)` whose Abel value has image `i(P)` in `𝒜(D)`, and whose value along an `E`-algebra
map `e : D → ℂ_p` is `y ∈ X(E)` when the value of `δ` along `e ∘ i` is the extension of `y` to
`O_E`.

Proof: `x_D` is the point with morphism `δ ∘ Spec i` to `𝒳` (`GoodModel.exists_toModel_eq`); its
Abel value is computed by `algebraPoint_abelValue`, and points are determined by their morphisms
to `𝒳` (`GoodModel.toModel_injective`). -/
theorem exists_disk_curvePoint (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒢.curve.sch.left)
    (hδ : δ ≫ 𝒢.curve.sch.hom =
      Spec.map (CommRingCat.ofHom (PowerSeries.C.comp (integralMap (comap_intSubring p E)))))
    (P : 𝒢.jac.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E))))
    (hP : (Additive.toMul P).left = δ ≫ 𝒢.abel.left) :
    ∃ xD : SAV.spec k D ⟶ X.baseChange k,
      𝒢.jac.algebraPoint D (abelValue 𝒥 z xD) =
        𝒢.jac.pointMap i (comp_C_comp_integralMap p hi) P ∧
      ∀ (e : D →ₐ[E] ℂ_[p]) (y : SAV.spec k E ⟶ X.baseChange k)
        (a : Spec (.of (intSubring p E)) ⟶ 𝒢.curve.sch.left),
        Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a =
          𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom) →
        Spec.map (CommRingCat.ofHom ((e : D →+* ℂ_[p]).comp i)) ≫ δ =
          Spec.map (CommRingCat.ofHom (((e : D →+* ℂ_[p]).comp i).comp PowerSeries.C)) ≫ a →
        SAV.specMap (e.restrictScalars k) ≫ xD = SAV.specMap E.val ≫ y := by
  have hg : (Spec.map (CommRingCat.ofHom i) ≫ δ) ≫ 𝒢.curve.sch.hom =
      Spec.map (CommRingCat.ofHom ((algebraMap k D).comp
        (algebraMap (placeSubring p (algebraMap k ℂ_[p])) k))) := by
    rw [Category.assoc, hδ, specMap_ofHom_comp, comp_C_comp_integralMap p hi]
  obtain ⟨x, hx⟩ := 𝒢.curve.exists_toModel_eq _ hg
  refine ⟨x ≫ (curveSelfIso (X := X)).inv, ?_, fun e y a hay hδe => ?_⟩
  · rw [algebraPoint_abelValue]
    apply 𝒢.jac.pointOf_ext
    change 𝒢.curve.toModel ((x ≫ (curveSelfIso (X := X)).inv) ≫ (curveSelfIso (X := X)).hom) ≫
        𝒢.abel.left = Spec.map (CommRingCat.ofHom i) ≫ (Additive.toMul P).left
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, hx, hP, Category.assoc]
  · have hC : ((e : D →+* ℂ_[p]).comp i).comp PowerSeries.C =
        E.val.toRingHom.comp (algebraMap (intSubring p E) E) := by
      ext t
      simp only [RingHom.comp_apply, hi]
      exact e.commutes _
    rw [← cancel_mono (curveSelfIso (X := X)).hom, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply 𝒢.curve.toModel_injective
    rw [𝒢.curve.toModel_specMap, 𝒢.curve.toModel_specMap, hx, ← hay, specMap_ofHom_comp_assoc,
      specMap_ofHom_comp_assoc, ← hC]
    exact hδe

/-- **The Abel value over the disk of a point over `E`** (draft §4, `splitlocal.tex` l.258). Let
`y ∈ X(E)` extend to `a : Spec O_E → 𝒳`, let `P ∈ 𝒜(O_E)` be `ι ∘ a`, and let `i : O_E[[w]] → D`
be `O_E → E → D` on constants. The Abel value of `y` over `D` has image `i(P)` in `𝒜(D)`, for
`P` as a constant point of `𝒜(O_E[[w]])`.

Proof: the Abel value of `y` is the image of `ι ∘ a` (`algebraPoint_abelValue`), and
`GoodModel.algebraPoint` is natural (`GoodModel.algebraPoint_map`). -/
theorem algebraPoint_map_abelValue (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (y : SAV.spec k E ⟶ X.baseChange k) (a : Spec (.of (intSubring p E)) ⟶ 𝒢.curve.sch.left)
    (hay : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a =
      𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom))
    (P : 𝒢.jac.PointOf (integralMap (comap_intSubring p E)))
    (hP : (Additive.toMul P).left = a ≫ 𝒢.abel.left) :
    𝒢.jac.algebraPoint D ((ofTC 𝒥.J).map (IsScalarTower.toAlgHom k E D) (abelValue 𝒥 z y)) =
      𝒢.jac.pointMap i (comp_C_comp_integralMap p hi)
        (𝒢.jac.pointMap (PowerSeries.C (R := intSubring p E)) rfl P) := by
  have hiC : i.comp PowerSeries.C = (algebraMap E D).comp (algebraMap (intSubring p E) E) :=
    RingHom.ext hi
  rw [SAV.AbVar.GoodModel.algebraPoint_map, algebraPoint_abelValue]
  apply 𝒢.jac.pointOf_ext
  change Spec.map (CommRingCat.ofHom (algebraMap E D)) ≫
      𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom) ≫ 𝒢.abel.left =
    Spec.map (CommRingCat.ofHom i) ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C (R := intSubring p E))) ≫ (Additive.toMul P).left
  rw [hP, specMap_ofHom_comp_assoc, hiC, ← specMap_ofHom_comp_assoc, reassoc_of% hay]

variable [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [IsScalarTower ℚ_[p] k ℂ_[p]]

/-- **The disk through two congruent points of the curve** (draft §4, `splitlocal.tex`
l.252–255). Let `a, a' : Spec O_E → 𝒳` extend points `y, y' ∈ X(E)` whose Abel images agree
modulo `p^{b+s+1}` over `O_{ℂ_p}`. There is `δ : Spec O_E[[w]] → 𝒳` over `O` whose value along a
ring map `ε` is `a` if `ε(w) = ε(p^s)`, and `a'` if `ε(p^{b+1} w) = 0`.

Proof: `a` and `a'` agree modulo `p^{b+s+1}`, since `ι` is a closed immersion
(`intSubringReduction_comp_eq`); `𝒳` is smooth over `O`, so they are joined by a disk
(`exists_powerSeries_interpolation_rescale`). -/
theorem exists_disk_curve (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (E : IntermediateField k ℂ_[p])
    (b s : ℕ) (y y' : SAV.spec k E ⟶ X.baseChange k)
    (h : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y)) =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y')))
    (a a' : Spec (.of (intSubring p E)) ⟶ 𝒢.curve.sch.left)
    (ha : a ≫ 𝒢.curve.sch.hom = Spec.map (CommRingCat.ofHom (integralMap (comap_intSubring p E))))
    (ha' : a' ≫ 𝒢.curve.sch.hom =
      Spec.map (CommRingCat.ofHom (integralMap (comap_intSubring p E))))
    (hay : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a =
      𝒢.curve.toModel (y ≫ (curveSelfIso (X := X)).hom))
    (hay' : Spec.map (CommRingCat.ofHom (algebraMap (intSubring p E) E)) ≫ a' =
      𝒢.curve.toModel (y' ≫ (curveSelfIso (X := X)).hom)) :
    ∃ δ : Spec (.of (PowerSeries (intSubring p E))) ⟶ 𝒢.curve.sch.left,
      δ ≫ 𝒢.curve.sch.hom =
        Spec.map (CommRingCat.ofHom (PowerSeries.C.comp (integralMap (comap_intSubring p E)))) ∧
      (∀ {T : Type} [CommRing T] (ε : PowerSeries (intSubring p E) →+* T),
        ε PowerSeries.X = ε (PowerSeries.C ((p : intSubring p E) ^ s)) →
          Spec.map (CommRingCat.ofHom ε) ≫ δ =
            Spec.map (CommRingCat.ofHom (ε.comp PowerSeries.C)) ≫ a) ∧
      (∀ {T : Type} [CommRing T] (ε : PowerSeries (intSubring p E) →+* T),
        ε (PowerSeries.C ((p : intSubring p E) ^ (b + 1))) * ε PowerSeries.X = 0 →
          Spec.map (CommRingCat.ofHom ε) ≫ δ =
            Spec.map (CommRingCat.ofHom (ε.comp PowerSeries.C)) ≫ a') := by
  have hcong := intSubringReduction_comp_eq 𝒥 z p hg 𝒢 E (b + s) y y' h a a' ha ha' hay hay'
  have hp0 := natCast_mem_maximalIdeal p
  have : IsLocalRing (PadicComplexInt p ⧸ Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)}) :=
    isLocalRing_padicComplexInt_mod p hp0 (b + s)
  have : IsLocalHom (intSubringReduction p E (b + s)) :=
    isLocalHom_intSubringReduction p E hp0 (b + s)
  have hpO : (p : intSubring p E) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hker : RingHom.ker (intSubringReduction p E (b + s)) ≤
      Ideal.span {(p : intSubring p E) ^ (b + 1 + s)} := by
    rw [ker_intSubringReduction, show b + s + 1 = b + 1 + s by omega]
  exact exists_powerSeries_interpolation_rescale 𝒢.curve.sch.hom
    (integralMap (comap_intSubring p E)) hpO (b + 1) s a a' ha ha'
    (intSubringReduction p E (b + s)) hker hcong

/-- **The disk of curve points through two congruent points** (draft §4, `splitlocal.tex`
l.252–258). Let `y, y' ∈ X(E)` have Abel images congruent modulo `p^{b+s+1}` on `𝒜`, and let
`i : O_E[[w]] → D` be `O_E → E → D` on constants, for a `k`-algebra `D`. There are `x_D ∈ X(D)`
and a point `Y` of `𝒜(O_E[[w]])` that vanishes wherever `p^{b+1} w = 0`, with
`ι(x_D) − ι(y') = i(Y)` in `𝒜(D)`, such that `x_D(e) = y'` for every `E`-algebra map
`e : D → ℂ_p` with `e(w) = 0`, and `x_D(e) = y` when `e(w) = p^s`.

Proof: extend `y, y'` to `a, a' ∈ 𝒳(O_E)` (`exists_lift_of_valuationSubring`) and join them by a
disk `δ ∈ 𝒳(O_E[[w]])` (`exists_disk_curve`); `x_D` is its point over `D`
(`exists_disk_curvePoint`), and `Y = ι ∘ δ − ι ∘ a'` (`algebraPoint_map_abelValue`). -/
theorem exists_disk_curvePoint_of_reductionMod_eq (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b s : ℕ}
    (y y' : SAV.spec k E ⟶ X.baseChange k)
    (h : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y)) =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap E.val ≫ y')))
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t) :
    ∃ (xD : SAV.spec k D ⟶ X.baseChange k)
      (Y : 𝒢.jac.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E)))),
      (∀ {T : Type} [CommRing T] (ε : PowerSeries (intSubring p E) →+* T),
        ε (PowerSeries.C ((p : intSubring p E) ^ (b + 1))) * ε PowerSeries.X = 0 →
          𝒢.jac.pointMap ε rfl Y = 0) ∧
      𝒢.jac.algebraPoint D (abelValue 𝒥 z xD) -
          𝒢.jac.algebraPoint D
            ((ofTC 𝒥.J).map (IsScalarTower.toAlgHom k E D) (abelValue 𝒥 z y')) =
        𝒢.jac.pointMap i (comp_C_comp_integralMap p hi) Y ∧
      (∀ e : D →ₐ[E] ℂ_[p], e (i PowerSeries.X) = 0 →
        SAV.specMap (e.restrictScalars k) ≫ xD = SAV.specMap E.val ≫ y') ∧
      ∀ e : D →ₐ[E] ℂ_[p],
        e (i PowerSeries.X) = e (i (PowerSeries.C ((p : intSubring p E) ^ s))) →
          SAV.specMap (e.restrictScalars k) ≫ xD = SAV.specMap E.val ≫ y := by
  -- the extensions of `y` and `y'` to `O_E`, and the disk `x(t)` through them
  have hl := exists_lift_of_valuationSubring 𝒢.curve.sch (comap_intSubring p E) _
    (𝒢.curve.toModel_comp_hom (y ≫ (curveSelfIso (X := X)).hom))
  obtain ⟨a, ha, hay⟩ := hl
  have hl' := exists_lift_of_valuationSubring 𝒢.curve.sch (comap_intSubring p E) _
    (𝒢.curve.toModel_comp_hom (y' ≫ (curveSelfIso (X := X)).hom))
  obtain ⟨a', ha', hay'⟩ := hl'
  obtain ⟨δ, hδ, hδ₁, hδ₀⟩ := exists_disk_curve p 𝒥 z hg 𝒢 E b s y y' h a a' ha ha' hay hay'
  -- the Abel images of `x(t)` and `y'`, and `x_D`
  obtain ⟨Pδ, hPδ⟩ := exists_pointOf_toMul_left_eq 𝒥 z 𝒢 δ hδ
  obtain ⟨Pa', hPa'⟩ := exists_pointOf_toMul_left_eq 𝒥 z 𝒢 a' ha'
  obtain ⟨xD, hxD, hval⟩ := exists_disk_curvePoint p 𝒥 z 𝒢 hi δ hδ Pδ hPδ
  refine ⟨xD, Pδ - 𝒢.jac.pointMap (PowerSeries.C (R := intSubring p E)) rfl Pa', ?_,
    (congrArg₂ (· - ·) hxD (algebraPoint_map_abelValue p 𝒥 z 𝒢 hi y' a' hay' Pa' hPa')).trans
      (map_sub _ _ _).symm,
    fun e he => hval e y' a' hay' (hδ₀ _ ?_), fun e he => hval e y a hay (hδ₁ _ he)⟩
  · -- `ι(x(t)) − ι(y')` vanishes wherever `p^{b+1} w = 0`
    intro T _ ε hε
    rw [map_sub, sub_eq_zero, pointMap_pointMap]
    apply 𝒢.jac.pointOf_ext
    change Spec.map (CommRingCat.ofHom ε) ≫ (Additive.toMul Pδ).left =
      Spec.map (CommRingCat.ofHom (ε.comp PowerSeries.C)) ≫ (Additive.toMul Pa').left
    rw [hPδ, hPa', ← Category.assoc, hδ₀ ε hε, Category.assoc]
  · change _ * e (i PowerSeries.X) = 0
    rw [he, mul_zero]

/-- **The division model over a `k`-algebra receiving the disk** (draft §4, `splitlocal.tex`
l.252–266). Let `p` be odd, `x' ∈ X(K'_0)` and `u'' ∈ J(K'_0)` with `ι(x') = [p^b] u''`, and
`x ∈ X(K')` with `ι(x) ≡ ι(x')` modulo `p^{b+s+1}` on `𝒜`. Let `E ⊇ K'` be finite, `D` a
`k`-algebra with a ring map `i : O_E[[w]] → D` that is `O_E → E → D` on constants, and
`e₀, e₁ : D → ℂ_p` `E`-algebra maps taking `O_E[[w]]` into `O_{ℂ_p}`, with `e₀(w) = 0` and
`e₁(w) = p^s`. There are `x_D ∈ X(D)` and `u_D ∈ J(D)` with `ι(x_D) = [p^b] u_D`,
`x_D(e₀) = x'`, `u_D(e₀) = u''`, `x_D(e₁) = x`, and `u_D(e₁) ≡ u''` modulo `p` on `𝒜`.

Proof: take the disk `x_D` of curve points through `x` and `x'` with `ι(x_D) − ι(x') = i(Y)`
(`exists_disk_curvePoint_of_reductionMod_eq`). The point `Y` vanishes wherever
`p^{b+1} w = 0`, so `i(Y) = [p^b] W` for a point `W` of `A(D)` with values in the `p`-ball
(`exists_disk_pow_smul`); put `u_D = u'' + W`. -/
theorem exists_disk_points (hp : p ≠ 2) (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) {b s : ℕ}
    (K' : IntermediateField k ℂ_[p]) (x' : SAV.spec k (maxUnramified p k K') ⟶ X.baseChange k)
    (u'' : (ofTC 𝒥.J).Point (maxUnramified p k K')) (hu'' : abelValue 𝒥 z x' = p ^ b • u'')
    (x : SAV.spec k K' ⟶ X.baseChange k)
    (hx : 𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap K'.val ≫ x)) =
      𝒢.jac.reductionMod (comap_padicComplexInt p)
        (Ideal.span {(p : PadicComplexInt p) ^ (b + s + 1)})
        (abelValue 𝒥 z (SAV.specMap (maxUnramified p k K').val ≫ x')))
    (hE : FiniteDimensional k E) (hKE : K' ≤ E)
    {i : PowerSeries (intSubring p E) →+* D} (hi : ∀ t, i (PowerSeries.C t) = algebraMap E D t)
    (e₀ e₁ : D →ₐ[E] ℂ_[p]) (he₀ : ∀ r, ‖e₀ (i r)‖ ≤ 1) (he₁ : ∀ r, ‖e₁ (i r)‖ ≤ 1)
    (hX₀ : e₀ (i PowerSeries.X) = 0)
    (hX₁ : e₁ (i PowerSeries.X) = e₁ (i (PowerSeries.C ((p : intSubring p E) ^ s)))) :
    ∃ (xD : SAV.spec k D ⟶ X.baseChange k) (uD : (ofTC 𝒥.J).Point D),
      abelValue 𝒥 z xD = p ^ b • uD ∧
      SAV.specMap (e₀.restrictScalars k) ≫ xD = SAV.specMap (maxUnramified p k K').val ≫ x' ∧
      (ofTC 𝒥.J).map (e₀.restrictScalars k) uD =
        (ofTC 𝒥.J).map (maxUnramified p k K').val u'' ∧
      SAV.specMap (e₁.restrictScalars k) ≫ xD = SAV.specMap K'.val ≫ x ∧
      𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
          ((ofTC 𝒥.J).map (e₁.restrictScalars k) uD) =
        𝒢.jac.reductionMod (comap_padicComplexInt p) (Ideal.span {(p : PadicComplexInt p)})
          ((ofTC 𝒥.J).map (maxUnramified p k K').val u'') := by
  have hK₀E : maxUnramified p k K' ≤ E :=
    (IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left).trans hKE
  have hy := specMap_val_comp_specMap_inclusion hKE x
  have hy' := specMap_val_comp_specMap_inclusion hK₀E x'
  rw [← hy, ← hy'] at hx
  obtain ⟨xD, Y, hY, hxD, hv₀, hv₁⟩ :=
    exists_disk_curvePoint_of_reductionMod_eq p 𝒥 z hg 𝒢 _ _ hx hi
  obtain ⟨W, hW, hWe⟩ := exists_disk_pow_smul p hp 𝒢.jac hE hi b Y hY
  -- `u_D = u'' + W`
  have hu : p ^ b • (ofTC 𝒥.J).map (IsScalarTower.toAlgHom k E D)
      ((ofTC 𝒥.J).map (IntermediateField.inclusion hK₀E) u'') =
      (ofTC 𝒥.J).map (IsScalarTower.toAlgHom k E D)
        (abelValue 𝒥 z (SAV.specMap (IntermediateField.inclusion hK₀E) ≫ x')) := by
    rw [abelValue_specMap_comp, hu'', map_nsmul, map_nsmul]
  refine ⟨xD, (ofTC 𝒥.J).map (IsScalarTower.toAlgHom k E D)
      ((ofTC 𝒥.J).map (IntermediateField.inclusion hK₀E) u'') + W, ?_, (hv₀ e₀ hX₀).trans hy',
    ?_, (hv₁ e₁ hX₁).trans hy, ?_⟩
  · rw [smul_add, hu]
    exact eq_add_nsmul_of_injective (𝒢.jac.bijective_algebraPoint D).1 (hxD.trans hW.symm)
  · rw [map_restrictScalars_map_inclusion_add, (hWe e₀ he₀).2 hX₀, add_zero]
  · rw [map_restrictScalars_map_inclusion_add, map_add, (hWe e₁ he₁).1, add_zero]

end Curve

end SectionConjecture.SplitLocal
