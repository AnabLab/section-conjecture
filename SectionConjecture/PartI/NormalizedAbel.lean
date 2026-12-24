import SectionConjecture.PartI.AbelPushforward
import SectionConjecture.PartI.PoleCentres

/-!
# Normalized Abel points from the pole divisor of a function

Let `X/K` be a curve with generic point `η : Spec E → X` (so `E = K(X)`), `𝒥` a coherent system
of Abel–Jacobi maps for `X` (`SmoothProjCurve.AbelJacobiSystem`), `k/K` algebraically closed and
`L = Frac(k ⊗_K E)` the function field of `X_k`. Over `k` the places `R` of `L` are the points
`z_R ∈ X(k)`, by their centres (`ConstantExtension.tensorCentre`). An embedding `ι : E → k` over `K`
gives the point `η_ι ∈ X(k)`.

For a function `x ∈ E^×`, let `D = Σ_R n_R R` be the pole divisor of `1 ⊗ x` in `L`. The
*normalized Abel point* of `(ι, x)` is
`normalizedAbel 𝒥 η hL ι x = Σ_R n_R · AJ_{z_R}(η_ι) ∈ J(k)`,
the sum of the Abel–Jacobi values of `η_ι` based at the poles of `x`. In divisor terms it is the
class of `deg(D)·η_ι − D`. This is the normalized Abel point of cuttest.tex (`eq:mv`) with the
canonical divisor replaced by the pole divisor of a function on the base curve: it is defined at
the generic point of every finite cover of `X` at once, and it is compatible with the norm along
finite maps, because the pole divisor of `x` on a cover is the conorm of its pole divisor on `X`
(TauCeti's `Divisor.conorm_poles`). No canonical divisor, Riemann–Hurwitz formula or Abel's
theorem is needed.

* `normalizedAbel`: the definition;
* `exists_normalizedAbel_eq`: for `x` transcendental over `K`, the point is a nonzero multiple
  `-deg(D)` of the generic Abel value at a point defined over `K̄`, up to a point of `J(K̄)`
  (proved from `PartI/PoleCentres.lean`);
* `map_normalizedAbel`: it is fixed by every `σ ∈ Aut(k/K)` fixing `ι(E)` (proved);
* `homPoint_pushforward_normalizedAbel`: the pushforward along a finite map `π : Y → X`
  compatible with the generic points sends the point of `Y` to `[K(Y) : K(X)]` times the point
  of `X` (proved from `PartI/AbelPushforward.lean`).

In the proof of Theorem 7.5 (cuttest.tex l.64–70) they give the generic values of the levels of
the tower of covers `C_n → X`, with `x` one fixed nonconstant function on the base curve `X`:
the first makes them Abel values of the required shape, the second makes them rational over the
field of definition, and the third relates the levels through the transition maps `C_m → C_n`.
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV AbelKummer ConstantExtension
open scoped TensorProduct

section Definition

variable {K E k L : Type} [Field K] [Field E] [Algebra K E] [Field k] [Algebra K k]
  [Field L] [Algebra k L] [Algebra (k ⊗[K] E) L] [IsScalarTower k (k ⊗[K] E) L]
  [IsFractionRing (k ⊗[K] E) L]

/-- The Abel–Jacobi value of `η_ι = η ∘ Spec ι ∈ X(k)` based at the centre of a place `R` of
`L = Frac(k ⊗_K E)`. -/
def placeAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k)
    (R : TauCeti.Place k L) : (ofTC 𝒥.J).Point k :=
  abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (tensorCentre η hL R)))
    (AlgHom.id K k) (specMap ι ≫ η)

/-- **The normalized Abel point of `(ι, x)`.** For `x ∈ E^×` with pole divisor
`D = Σ_R n_R R` of `1 ⊗ x` in `L = Frac(k ⊗_K E)`, the sum `Σ_R n_R · AJ_{z_R}(η_ι)` of the
Abel–Jacobi values of `η_ι` based at the poles `z_R ∈ X(k)` of `x`: the class of
`deg(D)·η_ι − D` in `J(k)`. -/
def normalizedAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ) :
    (ofTC 𝒥.J).Point k :=
  abelSum (placeAbel 𝒥 η hL ι)
    (TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x))

/-- **Shape of the normalized Abel point.** For `x ∈ E` transcendental over `K`, the normalized
Abel point is `m` times the generic Abel value at a point of `X` defined over `K̄`, up to a point
of `J(K̄)`, with `m = -deg(D) ≠ 0`.

Fix a `K`-embedding `κ : K̄ → k`. The centres of the poles `R` of `1 ⊗ x` are defined over `K̄`:
`z_R = κ q_R` (`exists_tensorCentre_eq_specMap_comp`). For a fixed pole `R₀`,
`AJ_{z_R}(η_ι) = -AJ_η(κ q_{R₀}) - κ(AJ_{q_{R₀}}(q_R))` (`abelValue_basePoint_eq`), so
`m = -deg(D)` and `t = -Σ_R n_R AJ_{q_{R₀}}(q_R)`. The degree of `D` is `[L : k(x)] > 0`
(TauCeti's `Divisor.degree_poles`), since `x` stays transcendental over `k`
(`ConstantExtension.inc_transcendental`). -/
theorem exists_normalizedAbel_eq [IsAlgClosed k] {X : SmoothProjCurve K}
    (𝒥 : X.AbelJacobiSystem) (η : spec K E ⟶ X.toOver) (hflat : Flat η.left)
    (hmono : Mono η.left) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ)
    (hx : Transcendental K (x : E)) :
    ∃ (m : ℤ) (_ : m ≠ 0) (q : spec K (AlgebraicClosure K) ⟶ X.toOver)
      (κ : AlgebraicClosure K →ₐ[K] k) (t : (ofTC 𝒥.J).Point (AlgebraicClosure K)),
      normalizedAbel 𝒥 η hL ι x =
        m • abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q) + (ofTC 𝒥.J).map κ t := by
  have hE := isFunctionField_of_genericPoint X η hflat hmono
  set u := Units.map (inc (K := K) k L).toMonoidHom x
  set D := TauCeti.Divisor.poles hL u with hD
  -- `1 ⊗ x` stays transcendental over `k`, so its pole divisor has positive degree
  have hu : Transcendental k (u : L) :=
    inc_transcendental (PicardDivisible.isCurveFunctionField_of_isAlgClosed hL) hx
  have : FiniteDimensional (IntermediateField.adjoin k {(u : L)}) L :=
    hL.finiteDimensional_adjoin hu
  have hdeg : 0 < TauCeti.Divisor.degree D := by
    rw [hD, TauCeti.Divisor.degree_poles hL u hu]
    exact_mod_cast Module.finrank_pos
  -- the centres of the poles are defined over `K̄`
  let κ : AlgebraicClosure K →ₐ[K] k := IsAlgClosed.lift
  have hq (R : TauCeti.Place k L) (hR : R ∈ D.support) :
      ∃ q : spec K (AlgebraicClosure K) ⟶ X.toOver, tensorCentre η hL R = specMap κ ≫ q := by
    refine exists_tensorCentre_eq_specMap_comp η hE hL κ R (x := (x : E)) fun h ↦ ?_
    rw [TauCeti.Place.mem_integers_iff_ord_nonneg] at h
    exact (not_lt.mpr h) ((TauCeti.Divisor.mem_support_poles_iff hL).mp hR)
  obtain ⟨R₀, hR₀⟩ : D.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h ↦ by
    rw [h, map_zero] at hdeg
    exact lt_irrefl 0 hdeg
  obtain ⟨q₀, -⟩ := hq R₀ hR₀
  have : Nonempty (spec K (AlgebraicClosure K) ⟶ X.toOver) := ⟨q₀⟩
  choose! q hq using hq
  -- the computation
  set G := abelValue (ofTC 𝒥.J) (𝒥.genericAbel η) ι (specMap κ ≫ q₀)
  let γ : TauCeti.Place k L → (ofTC 𝒥.J).Point (AlgebraicClosure K) := fun R ↦
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi (AlgebraicClosure K) (X.rationalPointOfSpec q₀))
      (AlgHom.id K (AlgebraicClosure K)) (q R)
  refine ⟨-TauCeti.Divisor.degree D, neg_ne_zero.mpr hdeg.ne', q₀, κ, -abelSum γ D, ?_⟩
  have hα : abelSum (placeAbel 𝒥 η hL ι) D =
      abelSum (fun R ↦ -G - (ofTC 𝒥.J).map κ (γ R)) D := by
    simp only [abelSum, Finsupp.liftAddHom_apply]
    refine Finsupp.sum_congr fun R hR ↦ ?_
    rw [placeAbel, hq R hR, abelValue_basePoint_eq 𝒥 η ι κ q₀ (q R)]
  have hdeg1 (R : TauCeti.Place k L) : R.degree = 1 :=
    R.degree_eq_one_of_isAlgClosed_of_isFunctionField hL
  have key (D' : TauCeti.Divisor k L) :
      abelSum (fun R ↦ -G - (ofTC 𝒥.J).map κ (γ R)) D' =
        (-TauCeti.Divisor.degree D') • G + (ofTC 𝒥.J).map κ (-abelSum γ D') := by
    induction D' using Finsupp.induction_linear with
    | zero => simp only [map_zero, neg_zero, zero_smul, add_zero]
    | add D₁ D₂ h₁ h₂ =>
      simp only [map_add, h₁, h₂, neg_add, add_smul]
      abel
    | single P n =>
      rw [abelSum_single, abelSum_single, TauCeti.Divisor.degree_single, hdeg1, Nat.cast_one,
        mul_one, map_neg, map_zsmul, smul_sub, smul_neg, neg_smul]
      abel
  rw [normalizedAbel, ← hD, hα, key]

/-- Moving the base point by `σ ∈ Aut(k/K)` moves an Abel–Jacobi value of a `σ`-fixed point by
`σ`: `AJ_{σ(z)}(w) = σ(AJ_z(w))` when `σ(w) = w`. -/
theorem abelValue_specMap_basePoint {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (σ : k ≃ₐ[K] k) (z w : spec K k ⟶ X.toOver) (hw : specMap σ.toAlgHom ≫ w = w) :
    abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec (specMap σ.toAlgHom ≫ z)))
        (AlgHom.id K k) w =
      (ofTC 𝒥.J).map σ.toAlgHom
        (abelValue (ofTC 𝒥.J) (𝒥.abelJacobi k (X.rationalPointOfSpec z)) (AlgHom.id K k) w) := by
  have h₁ := abelValue_abelJacobi_translate 𝒥 z (specMap σ.toAlgHom ≫ z) w
  have h₂ := abelValue_specMap 𝒥 σ z w
  rw [hw] at h₂
  rw [h₁, sub_eq_iff_eq_add]
  exact h₂

/-- The pole divisor of `1 ⊗ x` is fixed by the action of `σ ∈ Aut(k/K)` on `L`. -/
theorem transport_poles_inc [IsAlgClosed k] (hL : TauCeti.IsFunctionField k L) (σ : k ≃ₐ[K] k)
    (x : Eˣ) :
    transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
        (extendConstants_algebraMap_const σ)
        (TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x)) =
      TauCeti.Divisor.poles hL (Units.map (inc (K := K) k L).toMonoidHom x) := by
  set u := Units.map (inc (K := K) k L).toMonoidHom x
  have hu : Units.map (extendConstants (E := E) (L := L) σ : L →* L) u = u :=
    Units.ext (extendConstants_inc (K := K) σ (x : E))
  have hp := transport_principal σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
    (extendConstants_algebraMap_const σ) hL u
  rw [hu] at hp
  refine TauCeti.AlgebraicGeometry.WeilDivisor.ext fun R ↦ ?_
  have hR := congrArg (fun D : TauCeti.Divisor k L ↦ D.coeff R) hp
  simp only [coeff_transport, TauCeti.Divisor.coeff_principal] at hR
  rw [coeff_transport, TauCeti.Divisor.coeff_poles, TauCeti.Divisor.coeff_poles, hR]

/-- **Rationality of the normalized Abel point.** Every `σ ∈ Aut(k/K)` fixing `ι(E)` fixes the
normalized Abel point of `(ι, x)`: `σ` permutes the poles of `1 ⊗ x` and moves their centres by
`σ` (`tensorCentre_transport`), and it fixes `η_ι`. -/
theorem map_normalizedAbel [IsAlgClosed k] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
    (η : spec K E ⟶ X.toOver) (hL : TauCeti.IsFunctionField k L) (ι : E →ₐ[K] k) (x : Eˣ)
    (σ : k ≃ₐ[K] k) (hσ : σ.toAlgHom.comp ι = ι) :
    (ofTC 𝒥.J).map σ.toAlgHom (normalizedAbel 𝒥 η hL ι x) = normalizedAbel 𝒥 η hL ι x := by
  have hw : specMap σ.toAlgHom ≫ specMap ι ≫ η = specMap ι ≫ η := by
    rw [← Category.assoc, ← specMap_comp, hσ]
  have hs : ∀ R, placeAbel 𝒥 η hL ι (TauCeti.Place.equivOfRingEquiv σ.toRingEquiv
      (extendConstants (E := E) (L := L) σ) (extendConstants_algebraMap_const σ) R) =
        (ofTC 𝒥.J).map σ.toAlgHom (placeAbel 𝒥 η hL ι R) := by
    intro R
    unfold placeAbel
    rw [tensorCentre_transport η hL σ R]
    exact abelValue_specMap_basePoint 𝒥 σ _ _ hw
  unfold normalizedAbel
  rw [← abelSum_transport σ.toRingEquiv (extendConstants (E := E) (L := L) σ)
    (extendConstants_algebraMap_const σ) _ _ hs, transport_poles_inc]

end Definition

section Pushforward

variable {K k : Type} [Field K] [Field k] [Algebra K k]

/-- **Norm compatibility of normalized Abel points.** Let `π : Y → X` be a map of curves over a
perfect field `K` that is compatible with generic points `η_Y : Spec K(Y) → Y` and
`η_X : Spec K(X) → X` for a finite extension `K(X) ⊆ K(Y)`. For `x ∈ K(X)^×` and `ι : K(Y) → k`,
the pushforward `π_* : J_Y → J_X` sends the normalized Abel point of `(ι, x)` on `Y` to
`[K(Y) : K(X)]` times the normalized Abel point of `(ι|_{K(X)}, x)` on `X`.

Proof. Take the inclusion `L_X → L_Y` of the function fields over `k` (`fractionAlgebra`). The
pole divisor of `x` on `Y_k` is the conorm of its pole divisor on `X_k` (TauCeti's
`Divisor.conorm_poles`). The pushforward sends `AJ_z(η_ι)` to `AJ_{π(z)}(π(η_ι))`
(`homPoint_pushforward_abelValue`), `π(η_ι)` is the point `η_X` along `ι|_{K(X)}`, and the centre
of a place of `L_Y` maps to the centre of the place of `L_X` below it
(`tensorCentre_comp_restrict`).
Over the algebraically closed `k` the ramification indices of the places above a place of `L_X`
add up to `[L_Y : L_X]` (`abelSum_conorm_eq_finrank_smul`), which is `[K(Y) : K(X)]`
(`finrank_fractionAlgebra`). -/
theorem homPoint_pushforward_normalizedAbel [IsAlgClosed k] [PerfectField K]
    {X Y : SmoothProjCurve K} (𝒥X : X.AbelJacobiSystem) (𝒥Y : Y.AbelJacobiSystem)
    (π : Y.toOver ⟶ X.toOver) {EX EY : Type} [Field EX] [Algebra K EX] [Field EY] [Algebra K EY]
    [Algebra EX EY] [IsScalarTower K EX EY] [FiniteDimensional EX EY]
    (ηX : spec K EX ⟶ X.toOver) (hflatX : Flat ηX.left) (hmonoX : Mono ηX.left)
    (ηY : spec K EY ⟶ Y.toOver) (hflatY : Flat ηY.left) (hmonoY : Mono ηY.left)
    (hπ : ηY ≫ π = specMap (IsScalarTower.toAlgHom K EX EY) ≫ ηX)
    {LX LY : Type} [Field LX] [Algebra k LX] [Algebra (k ⊗[K] EX) LX]
    [IsScalarTower k (k ⊗[K] EX) LX] [IsFractionRing (k ⊗[K] EX) LX]
    [Field LY] [Algebra k LY] [Algebra (k ⊗[K] EY) LY]
    [IsScalarTower k (k ⊗[K] EY) LY] [IsFractionRing (k ⊗[K] EY) LY]
    (hLX : TauCeti.IsFunctionField k LX) (hLY : TauCeti.IsFunctionField k LY)
    (ι : EY →ₐ[K] k) (x : EXˣ) :
    AV.homPoint (A := ofTC 𝒥Y.J) (A' := ofTC 𝒥X.J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)) k
        (normalizedAbel 𝒥Y ηY hLY ι (Units.map (algebraMap EX EY : EX →* EY) x)) =
      Module.finrank EX EY •
        normalizedAbel 𝒥X ηX hLX (ι.comp (IsScalarTower.toAlgHom K EX EY)) x := by
  let _ := fractionAlgebra K k EX EY LX LY
  have _ := fractionAlgebra_isScalarTower (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have hrank := finrank_fractionAlgebra (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have _ : FiniteDimensional LX LY :=
    Module.finite_of_finrank_pos (hrank ▸ Module.finrank_pos)
  have hc := fractionAlgebra_algebraMap (K := K) (k := k) (EX := EX) (EY := EY) (LX := LX)
    (LY := LY)
  have hx : Units.map (algebraMap LX LY : LX →* LY) (Units.map (inc (K := K) k LX).toMonoidHom x) =
      Units.map (inc (K := K) k LY).toMonoidHom (Units.map (algebraMap EX EY : EX →* EY) x) :=
    Units.ext (hc ((1 : k) ⊗ₜ[K] (x : EX)))
  have hα (R : TauCeti.Place k LY) :
      AV.homPoint (A := ofTC 𝒥Y.J) (A' := ofTC 𝒥X.J)
        (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom (𝒥Y.pushforward 𝒥X π)) k
        (placeAbel 𝒥Y ηY hLY ι R) =
      placeAbel 𝒥X ηX hLX (ι.comp (IsScalarTower.toAlgHom K EX EY)) (R.restrict k LX) := by
    unfold placeAbel
    rw [homPoint_pushforward_abelValue, tensorCentre_comp_restrict π ηX ηY hπ hLX hLY hc R,
      Category.assoc, hπ, ← Category.assoc, ← specMap_comp]
  unfold normalizedAbel
  rw [← hx, ← TauCeti.Divisor.conorm_poles k LY hLX hLY, map_abelSum]
  simp_rw [hα]
  rw [abelSum_conorm_eq_finrank_smul hLX hLY, hrank]

end Pushforward

end SectionConjecture
