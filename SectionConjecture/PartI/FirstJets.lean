import SectionConjecture.PartI.LocalGoodModels
import SectionConjecture.PartI.Defect
import SectionConjecture.PartI.JetSchemes
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.NumberTheory.Padics.Complex

/-!
# First jets on the special fibre (#734, Lemma 2.3 `lem:firstjet`, weak form)

Draft §2, `intnorms.tex` l.232–311. For a smooth scheme `𝒵` over `O_k` (`k/ℚ_p` finite and
unramified), `jet(𝒵)` is the scheme over `F̄_p` representing `R ↦ 𝒵(W₂(R))`, through a residue
embedding and its unramified Witt lift `O_k → W(F̄_p)`. Lemma 2.3: "In `jet(𝒜)` the scheme
`jet(𝒳) ∩ [p] jet(𝒜)` is finite, with the second factor the scheme-theoretic image."

The proof of Lemma 2.5 (l.383–410) uses only a consequence for the jets of points
`V(t) = [p]·([M p^{n-1}] U(t))` over `F̄_p[[t]]/(t^N)`. Such a point lies in the image of `[p]` on
points, and the lemma is applied through "`V(t) mod p` takes its residual value in a fixed finite
set and is constant to order at least `N/c` in `t`, with `c` fixed". `LocalCover.firstJet` states
exactly this consequence, for points over `R = F̄_p[t]/(t^N)`, which needs no jet scheme. It
follows from Lemma 2.3: a finite `F̄_p`-scheme has finitely many points, and its local rings are
killed by a fixed power `c` of their maximal ideals. A map from `Spec R` sends the maximal
ideal to elements `f` with `f^c = 0`, that is, into `(t^{⌈N/c⌉})`.

`LocalCover.firstJet_finite` is Lemma 2.3 on these points, with the finite scheme written as
`Spec A` for a finite `F̄_p`-algebra `A`; `firstJet` is proved from it with `c = dim A`.

* `wittZero R : W₂(R) → R` is the zeroth Witt coordinate, induced by `WittVector.constantCoeff`.
* `truncPoly p N = F̄_p[t]/(t^N)`, with `truncPolyMap` for `m ≤ N`.
* `jetBase θ N : O_k → W(F̄_p) → W(F̄_p[t]/(t^N)) → W₂(F̄_p[t]/(t^N))` is the structure map of
  `W₂(R)`-points, for a ring map `θ : O_k → W(F̄_p)`. Every such `θ` is the Witt lift of a
  residue embedding: it kills `p` after `W(F̄_p) → F̄_p`, and `O_k/p` is the residue field
  because `k` is unramified.

Searched Mathlib, TauCeti and OAI: Mathlib has (truncated) Witt vectors, but none of them has
Greenberg functors or arithmetic jet spaces.
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory Polynomial

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- `F̄_p[t]/(t^N)`. -/
abbrev truncPoly (N : ℕ) : Type := F̄[X] ⧸ Ideal.span {(X : F̄[X]) ^ N}

/-- The quotient map `F̄_p[t]/(t^N) → F̄_p[t]/(t^m)` for `m ≤ N`. -/
def truncPolyMap {m N : ℕ} (h : m ≤ N) : truncPoly p N →+* truncPoly p m :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow X h))

/-- A nonzero polynomial is `X ^ r * q` with `q` prime to `X`. -/
private theorem exists_eq_X_pow_mul_not_dvd {f : F̄[X]} (hf : f ≠ 0) :
    ∃ (r : ℕ) (q : F̄[X]), f = X ^ r * q ∧ ¬ X ∣ q := by
  obtain ⟨q, hq, hdvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  simp only [map_zero, sub_zero] at hq hdvd
  exact ⟨_, q, hq, hdvd⟩

/-- If `y ^ d = 0` in `F̄_p[t]/(t^N)` and `(d + 1) m ≤ N`, then `y` vanishes in `F̄_p[t]/(t^m)`. -/
private theorem truncPolyMap_eq_zero_of_pow_eq_zero {d m N : ℕ} (h : m ≤ N)
    (hmN : (d + 1) * m ≤ N) {y : truncPoly p N} (hy : y ^ d = 0) : truncPolyMap p h y = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [truncPolyMap, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hy
  rcases eq_or_ne f 0 with rfl | hf
  · exact dvd_zero _
  obtain ⟨r, q, rfl, hq⟩ := exists_eq_X_pow_mul_not_dvd p hf
  have hcop : IsCoprime ((X : F̄[X]) ^ N) (q ^ d) :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 hq).pow
  rw [mul_pow, ← pow_mul] at hy
  have hle : N ≤ r * d :=
    (pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X).1
      (hcop.dvd_of_dvd_mul_right hy)
  have hmr : m ≤ r := by
    by_contra hlt
    have := not_le.1 hlt
    nlinarith
  exact (pow_dvd_pow X hmr).mul_right q

/-- In `F̄_p[t]/(t^N)`, the image of an element of a finite `F̄_p`-algebra `A` is killed by the
power `dim A` as soon as it is nilpotent. -/
private theorem pow_finrank_eq_zero {A : Type} [CommRing A] [Algebra F̄ A] [Module.Finite F̄ A]
    {N : ℕ} (g : A →ₐ[F̄] truncPoly p N) (b : A) (hb : IsNilpotent (g b)) :
    g b ^ Module.finrank F̄ A = 0 := by
  have hint : IsIntegral F̄ b := Algebra.IsIntegral.isIntegral b
  obtain ⟨r, q, hμ, hq⟩ := exists_eq_X_pow_mul_not_dvd p (minpoly.ne_zero hint)
  have hr : r ≤ Module.finrank F̄ A := by
    have hq0 : q ≠ 0 := by rintro rfl; exact hq (dvd_zero _)
    have := minpoly.natDegree_le (A := F̄) b
    rw [hμ, Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
      Polynomial.natDegree_X_pow] at this
    omega
  have hunit : IsUnit (Polynomial.aeval (g b) q) := by
    rw [← Polynomial.X_mul_divX_add q, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C]
    have hc : q.coeff 0 ≠ 0 := fun h ↦ hq (Polynomial.X_dvd_iff.2 h)
    exact ((Commute.all _ _).isNilpotent_mul_right hb).isUnit_add_right_of_commute
      ((isUnit_iff_ne_zero.2 hc).map (algebraMap F̄ (truncPoly p N))) (Commute.all _ _)
  have h0 : Polynomial.aeval (g b) (minpoly F̄ b) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hμ, map_mul, map_pow, Polynomial.aeval_X] at h0
  rw [← Nat.add_sub_cancel' hr, pow_add, hunit.mul_left_eq_zero.1 h0, zero_mul]

variable {O : Type} [CommRing O]

/-- The structure map `O → W(F̄_p) → W(F̄_p[t]/(t^N)) → W₂(F̄_p[t]/(t^N))` of jets over
`F̄_p[t]/(t^N)`, for a Witt lift `θ : O → W(F̄_p)`. -/
def jetBase (θ : O →+* WittVector p F̄) (N : ℕ) :
    O →+* TruncatedWittVector p 2 (truncPoly p N) :=
  (WittVector.truncate 2).comp ((WittVector.map (algebraMap F̄ (truncPoly p N))).comp θ)

variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]]
  [IsScalarTower ℚ_[p] k ℂ_[p]] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- **Lemma 2.3 (`lem:firstjet`) on `F̄_p[t]/(t^N)`-points** (draft §2 l.251–311). Let `p` be
odd, `k/ℚ_p` finite unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`, and
`θ : O_k → W(F̄_p)` a Witt lift. There are a finite `F̄_p`-algebra `A` and a morphism
`ρ : Spec A → 𝒜` such that the following holds for every `N`. For `Q ∈ 𝒜(W₂(F̄_p[t]/(t^N)))` with
`[p] Q` on `𝒳`, the image of `[p] Q` in `𝒜(F̄_p[t]/(t^N))` is `ρ` of an `F̄_p[t]/(t^N)`-point
of `Spec A` over `F̄_p`.

This is the lemma "in `jet(𝒜)` the scheme `jet(𝒳) ∩ [p] jet(𝒜)` is finite", read on points:
`Spec A` is that finite `F̄_p`-scheme, and `ρ` is its inclusion into `jet(𝒜)` followed by the
reduction `jet(𝒜) → 𝒜` induced by `wittZero : W₂(R) → R`. The `W₂(R)`-point `[p] Q` is an
`R`-point of `jet(𝒜)`: it lies in `jet(𝒳)` because it factors through `𝒳`, and in the
scheme-theoretic image of `[p]` because it is `[p]` of the `R`-point `Q`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` without sections, even on
finite covers, so `jet(𝒳)` contains no complete curve. The image of `[p]` on `jet(𝒜)` is proper,
because `[p]` factors through the special fibre of `𝒜`, so `jet(𝒳) ∩ [p] jet(𝒜)` is finite.
Needs further decomposition: the representability of `jet` (Greenberg), the torsor structure,
the absence of sections on finite covers, and the factorization of `[p]`. -/
theorem firstJet_finite (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra F̄ A) (_ : Module.Finite F̄ A)
      (ρ : Spec (.of A) ⟶ 𝒢.jac.sch.left),
      ∀ (N : ℕ) (Q : 𝒢.jac.PointOf (jetBase p θ N)),
        (∃ x : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = (Additive.toMul (p • Q)).left) →
        ∃ g : A →ₐ[F̄] truncPoly p N,
          Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ρ =
            Spec.map (CommRingCat.ofHom (wittZero p (truncPoly p N))) ≫
              (Additive.toMul (p • Q)).left := by
  classical
  obtain ⟨J𝒳⟩ := JetScheme.nonempty p θ 𝒢.curve.sch
  obtain ⟨J𝒜⟩ := JetScheme.nonempty p θ 𝒢.jac.sch
  obtain ⟨j, hj⟩ := J𝒳.exists_isHom J𝒜 𝒢.abel
  open scoped MonObj in
  obtain ⟨P, hP⟩ := J𝒜.exists_isHom J𝒜 (𝟙 𝒢.jac.sch ^ p)
  have := GoodModels.isClosedImmersion_abel 𝒥 z hg 𝒢
  have := J𝒳.isClosedImmersion_of_isHom J𝒜 𝒢.abel j hj
  have := JetScheme.isProper_image_pow 𝒢.jac J𝒜 P hP
  -- `Z = jet(𝒳) ∩ [p] jet(𝒜)` is a closed subscheme of `jet(𝒳)`, proper over `F̄_p`.
  let i₁ := Limits.pullback.fst j.left P.left.imageι
  have hπ : i₁ ≫ J𝒳.sch.hom =
      Limits.pullback.snd j.left P.left.imageι ≫ P.left.imageι ≫ J𝒜.sch.hom := by
    rw [← Limits.pullback.condition_assoc, Over.w j]
  have : IsProper (i₁ ≫ J𝒳.sch.hom) := by rw [hπ]; infer_instance
  have hfin : IsFinite (i₁ ≫ J𝒳.sch.hom) :=
    JetScheme.isFinite_of_isProper_curve 𝒥 z hp hk hg 𝒢 J𝒳 i₁
  let Z := Limits.pullback j.left P.left.imageι
  have : IsAffine Z := isAffine_of_isAffineHom (i₁ ≫ J𝒳.sch.hom)
  let ψ : CommRingCat.of F̄ ⟶ Γ(Z, ⊤) := Spec.preimage (Z.isoSpec.inv ≫ i₁ ≫ J𝒳.sch.hom)
  have hψ : Spec.map ψ = Z.isoSpec.inv ≫ i₁ ≫ J𝒳.sch.hom := Spec.map_preimage _
  have hψfin : ψ.hom.Finite := by
    rw [← IsFinite.SpecMap_iff, hψ]
    infer_instance
  let : Algebra F̄ Γ(Z, ⊤) := ψ.hom.toAlgebra
  have : Module.Finite F̄ Γ(Z, ⊤) := hψfin
  -- The universal point of `Z`, as a point of `jet(𝒜)`.
  let u : specOver (algebraMap F̄ Γ(Z, ⊤)) ⟶ J𝒜.sch :=
    Over.homMk (Z.isoSpec.inv ≫ i₁ ≫ j.left) (by
      change _ = Spec.map ψ
      rw [hψ, Category.assoc, Category.assoc, Over.w j])
  refine ⟨Γ(Z, ⊤), inferInstance, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (wittZero p Γ(Z, ⊤))) ≫ (J𝒜.equiv _ u).left, ?_⟩
  rintro N Q ⟨x, hx⟩
  let x' : specOver (jetBase p θ N) ⟶ 𝒢.curve.sch := Over.homMk x (by
    change x ≫ 𝒢.curve.sch.hom = _
    rw [← Over.w 𝒢.abel, ← Category.assoc, hx, Over.w (Additive.toMul (p • Q))])
  let ξ := (J𝒳.equiv (truncPoly p N)).symm x'
  let Q' : specOver (jetBase p θ N) ⟶ 𝒢.jac.sch := Additive.toMul Q
  let q := (J𝒜.equiv (truncPoly p N)).symm Q'
  have hξ : J𝒳.equiv (truncPoly p N) ξ = x' := (J𝒳.equiv _).apply_symm_apply x'
  have hq : J𝒜.equiv (truncPoly p N) q = Q' := (J𝒜.equiv _).apply_symm_apply Q'
  have hξq : ξ ≫ j = q ≫ P := by
    apply (J𝒜.equiv (truncPoly p N)).injective
    rw [hj, hP, hξ, hq]
    have hpow : Q' ≫ 𝟙 𝒢.jac.sch ^ p = Q' ^ p := by
      rw [MonObj.comp_pow, Category.comp_id]
    erw [hpow]
    ext
    change x ≫ _ = _
    rw [hx]
    exact congrArg Over.Hom.left
      (toMul_nsmul (α := specOver (jetBase p θ N) ⟶ 𝒢.jac.sch) p Q)
  let ℓ : Spec (.of (truncPoly p N)) ⟶ Z :=
    Limits.pullback.lift ξ.left (q.left ≫ P.left.toImage) (by
      rw [Category.assoc, Scheme.Hom.toImage_imageι, ← Over.comp_left, hξq, Over.comp_left])
  let φ : Γ(Z, ⊤) ⟶ CommRingCat.of (truncPoly p N) := Spec.preimage (ℓ ≫ Z.isoSpec.hom)
  have hφ : Spec.map φ = ℓ ≫ Z.isoSpec.hom := Spec.map_preimage _
  have hℓ : ℓ ≫ i₁ = ξ.left := Limits.pullback.lift_fst _ _ _
  have hψφ : ψ ≫ φ = CommRingCat.ofHom (algebraMap F̄ (truncPoly p N)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ, hψ, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hℓ]
    exact Over.w ξ
  let g : Γ(Z, ⊤) →ₐ[F̄] truncPoly p N :=
    { φ.hom with commutes' := fun c ↦ congrArg (fun f ↦ f.hom c) hψφ }
  refine ⟨g, ?_⟩
  have hu : specOverMap g.toRingHom g.comp_algebraMap ≫ u = ξ ≫ j := by
    ext
    change Spec.map (CommRingCat.ofHom φ.hom) ≫ Z.isoSpec.inv ≫ i₁ ≫ j.left = ξ.left ≫ j.left
    rw [CommRingCat.ofHom_hom, hφ, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hℓ]
  have hnat := J𝒜.equiv_naturality g u
  rw [hu, hj, hξ] at hnat
  have hleft := congrArg Over.Hom.left hnat
  change x ≫ 𝒢.abel.left = Spec.map (CommRingCat.ofHom (truncatedWittMap p g.toRingHom)) ≫
    (J𝒜.equiv _ u).left at hleft
  have hw : (wittZero p (truncPoly p N)).comp (truncatedWittMap p g.toRingHom) =
      g.toRingHom.comp (wittZero p Γ(Z, ⊤)) := by
    ext y
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 _ y
    simp only [RingHom.comp_apply, truncatedWittMap_truncate, wittZero,
      RingHom.liftOfSurjective_comp_apply]
    simp [WittVector.constantCoeff, WittVector.map_coeff]
  rw [← hx, hleft, ← Category.assoc, ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hw]

/-- A point over a truncated polynomial ring parametrized by a finite scheme becomes constant
at a shorter truncation, uniformly in the point. This applies to the intersection in Lemma 2.3
and to its finite pullbacks in the proof of Lemma 2.5. -/
theorem exists_constant_truncPoly {A : Type} [CommRing A] [Algebra F̄ A] [Module.Finite F̄ A]
    {Y : Scheme.{0}} (ρ : Spec (.of A) ⟶ Y) (s₀ : Spec (.of F̄) ⟶ Y) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ Y)) (c : ℕ),
      ∀ (N m : ℕ) (hmN : (c + 1) * m ≤ N) (P : Spec (.of (truncPoly p N)) ⟶ Y)
        (g : A →ₐ[F̄] truncPoly p N), Spec.map (CommRingCat.ofHom g.toRingHom) ≫ ρ = P →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom (truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN))) ≫ P =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  classical
  have := Fintype.ofFinite (A →ₐ[F̄] F̄)
  refine ⟨insert s₀ (Finset.univ.image fun e : A →ₐ[F̄] F̄ ↦
    Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ρ), Module.finrank F̄ A, ?_⟩
  intro N m hmN P g hg
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton (truncPoly p 0) := Ideal.Quotient.subsingleton_iff.2 (by simp)
    have : IsEmpty (Spec (.of (truncPoly p 0))) := inferInstanceAs (IsEmpty (PrimeSpectrum _))
    exact ⟨s₀, Finset.mem_insert_self _ _, isInitialOfIsEmpty.hom_ext _ _⟩
  have hN : N ≠ 0 := by nlinarith
  let ev : truncPoly p N →ₐ[F̄] F̄ := Ideal.Quotient.liftₐ _ (Polynomial.aeval (0 : F̄)) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [zero_pow hN])
  have hev (y : truncPoly p N) (hy : ev y = 0) : IsNilpotent y := by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨N, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine pow_dvd_pow_of_dvd (Polynomial.X_dvd_iff.2 ?_) N
    rw [Polynomial.coeff_zero_eq_aeval_zero]
    exact hy
  let e : A →ₐ[F̄] F̄ := ev.comp g
  have h' : m ≤ N := le_trans (Nat.le_mul_of_pos_left m (Nat.succ_pos _)) hmN
  have key : (truncPolyMap p h').comp g.toRingHom =
      (algebraMap F̄ (truncPoly p m)).comp e.toRingHom := by
    ext a
    have hb : IsNilpotent (g (a - algebraMap F̄ A (e a))) :=
      hev _ (by rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]; exact sub_self _)
    have h0 := truncPolyMap_eq_zero_of_pow_eq_zero p h' hmN (pow_finrank_eq_zero p g _ hb)
    rw [map_sub, AlgHom.commutes, map_sub, sub_eq_zero] at h0
    exact h0
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ρ,
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ e)), ?_⟩
  rw [← hg, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, key, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

/-- **First jets, in the form used for Lemma 2.5** (`lem:firstjet`, draft §2 l.251–311). Let `p` be
odd, `k/ℚ_p` finite unramified, `X/k` of genus `g ≥ 2` with good models `𝒳 → 𝒜` over `O_k`,
and `θ : O_k → W(F̄_p)` a Witt lift. There are a finite set `S` of `F̄_p`-points of `𝒜` and
`c` such that, whenever `(c + 1) m ≤ N`, the following holds. For `Q ∈ 𝒜(W₂(F̄_p[t]/(t^N)))` with
`[p] Q` on `𝒳`, the image of `[p] Q` in `𝒜(F̄_p[t]/(t^m))` is the constant point of some `s ∈ S`.

Proof in the draft: `jet(𝒳) → X₀` is a torsor under `F^* T_{X₀^{(p)}}` without sections, even on
finite covers, so `jet(𝒳)` contains no complete curve. The image of `[p]` on `jet(𝒜)` is proper,
so `jet(𝒳) ∩ [p] jet(𝒜)` is finite. -/
theorem firstJet (hp : p ≠ 2)
    (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p])))
    (θ : placeSubring p (algebraMap k ℂ_[p]) →+* WittVector p F̄) :
    ∃ (S : Finset (Spec (.of F̄) ⟶ 𝒢.jac.sch.left)) (c : ℕ),
      ∀ (N m : ℕ) (hmN : (c + 1) * m ≤ N) (Q : 𝒢.jac.PointOf (jetBase p θ N)),
        (∃ x : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ 𝒢.curve.sch.left,
          x ≫ 𝒢.abel.left = (Additive.toMul (p • Q)).left) →
        ∃ s ∈ S,
          Spec.map (CommRingCat.ofHom ((truncPolyMap p (le_trans (Nat.le_mul_of_pos_left m
              (Nat.succ_pos c)) hmN)).comp (wittZero p (truncPoly p N)))) ≫
            (Additive.toMul (p • Q)).left =
          Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p m))) ≫ s := by
  obtain ⟨A, _, _, _, ρ, hρ⟩ := firstJet_finite p 𝒥 z hp hk hg 𝒢 θ
  let s₀ : Spec (.of F̄) ⟶ 𝒢.jac.sch.left :=
    (Additive.toMul (0 : 𝒢.jac.PointOf (WittVector.constantCoeff.comp θ))).left
  obtain ⟨S, c, hc⟩ := exists_constant_truncPoly p ρ s₀
  refine ⟨S, c, fun N m hmN Q hQ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hρ N Q hQ
  rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact hc N m hmN _ g hg

end SectionConjecture.LocalCover
