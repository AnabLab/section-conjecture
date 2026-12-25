import SectionConjecture.PartI.SplitNear.SmoothLifting
import SectionConjecture.PartI.UnramifiedArc.Derivative
import SectionConjecture.PartI.UnramifiedArc.WittEval
import SectionConjecture.PartI.UnramifiedArc.Integers
import SectionConjecture.PartI.UnramifiedArc.WittLift

/-!
# Specializing an integral arc to a Witt jet and to a uniformizer

Draft §2, proof of Lemma 2.5 (`intnorms.tex`, lines 365–416).
-/

noncomputable section

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

/-- A point in a closed subscheme after specialization along `j` remains there after
specialization along any ring map with larger kernel. -/
theorem exists_factor_of_ker_le {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
    (a : Spec (.of R) ⟶ Y) (j : R →+* S) (v : R →+* T) (h : RingHom.ker j ≤ RingHom.ker v)
    (b : Spec (.of S) ⟶ X) (hb : b ≫ i = Spec.map (CommRingCat.ofHom j) ≫ a) :
    ∃ x : Spec (.of T) ⟶ X, x ≫ i = Spec.map (CommRingCat.ofHom v) ≫ a := by
  obtain ⟨x, hx⟩ := SplitLocal.exists_factor_of_ker_eq i a j _ rfl b hb
  let ψ := Ideal.Quotient.lift (RingHom.ker j) v (fun _ hx ↦ h hx)
  refine ⟨Spec.map (CommRingCat.ofHom ψ) ≫ x, ?_⟩
  rw [Category.assoc, hx, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Two points in a separated scheme agreeing after one specialization also agree
after any other specialization with larger kernel. -/
theorem comp_eq_of_ker_le {X Y : Scheme.{0}} (f : X ⟶ Y) [IsSeparated f]
    (a b : Spec (.of R) ⟶ X) (hab : a ≫ f = b ≫ f)
    (j : R →+* S) (v : R →+* T) (h : RingHom.ker j ≤ RingHom.ker v)
    (he : Spec.map (CommRingCat.ofHom j) ≫ a = Spec.map (CommRingCat.ofHom j) ≫ b) :
    Spec.map (CommRingCat.ofHom v) ≫ a = Spec.map (CommRingCat.ofHom v) ≫ b := by
  obtain ⟨x, hx⟩ := exists_factor_of_ker_le (pullback.diagonal f) (pullback.lift a b hab)
    j v h (Spec.map (CommRingCat.ofHom j) ≫ a) (by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst]
      · simpa only [Category.assoc, pullback.diagonal_snd, Category.comp_id,
          pullback.lift_snd] using he)
  have h₁ := congrArg (· ≫ pullback.fst f f) hx
  have h₂ := congrArg (· ≫ pullback.snd f f) hx
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

/-- To transport the condition of lying on a closed subscheme from one specialization
of an arc to another, it suffices to compare kernels on regular functions near its image.
The derivative bound in Lemma 2.5 only holds for such functions. -/
theorem exists_factor_of_ker_le_on_chart [IsLocalRing R] {X Y : Scheme.{0}}
    (i : X ⟶ Y) [IsClosedImmersion i] (a : Spec (.of R) ⟶ Y) (j : R →+* S) (v : R →+* T)
    (h : ∀ (B : Type) [CommRing B] (u : Spec (.of B) ⟶ Y) [Mono u] (g : B →+* R),
      Spec.map (CommRingCat.ofHom g) ≫ u = a →
        ∀ b : B, j (g b) = 0 → v (g b) = 0)
    (b : Spec (.of S) ⟶ X) (hb : b ≫ i = Spec.map (CommRingCat.ofHom j) ≫ a) :
    ∃ x : Spec (.of T) ⟶ X, x ≫ i = Spec.map (CommRingCat.ofHom v) ≫ a := by
  obtain ⟨B, u, hu, y, hy⟩ := Y.exists_Spec_apply_eq (a (IsLocalRing.closedPoint R))
  have hrange : Set.range a ⊆ Set.range u := by
    rintro _ ⟨z, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint z).map a.continuous).mem_open
      u.isOpenEmbedding.isOpen_range ⟨y, hy⟩
  obtain ⟨g, hg⟩ := Spec.map_surjective (IsOpenImmersion.lift u a hrange)
  have he : Spec.map (CommRingCat.ofHom g.hom) ≫ u = a := by
    change Spec.map g ≫ u = _
    rw [hg, IsOpenImmersion.lift_fac]
  have hker : RingHom.ker (j.comp g.hom) ≤ RingHom.ker (v.comp g.hom) :=
    fun x hx ↦ h B u g.hom he x hx
  rw [← he, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at hb ⊢
  exact exists_factor_of_ker_le i u _ _ hker b hb

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory
open scoped MonObj

variable (p : ℕ) [Fact p.Prime]

local notation "F̄" => AlgebraicClosure (ZMod p)

variable {k : Type} [Field k] {A : SAV.AbVar k} {O : ValuationSubring k}
    (𝒜 : A.GoodModel O) {R : Type} [CommRing R] (f : O →+* R)

/-- An integral arc whose `[p^n]`-multiple specializes into a closed subscheme also
lands there after taking the Witt jet, provided the Eisenstein estimate holds for series
vanishing at the chosen specialization with derivative divisible by `p^n`.
This is the use of Lemma 2.4 in Lemma 2.5 (draft §2, lines 377–399). -/
theorem exists_witt_factor_of_eisenstein [IsLocalRing R] (τ : R →+* WittVector p F̄)
    (v : PowerSeries R →+* PadicComplexInt p) (n N : ℕ)
    (h : ∀ G : PowerSeries R, v G = 0 →
      (∀ j : ℕ, (p : R) ^ n ∣ ((j + 1 : ℕ) : R) * PowerSeries.coeff (j + 1) G) →
      ∀ i < N, (p : R) ^ 2 ∣ PowerSeries.coeff i G)
    {X : Scheme.{0}} (i : X ⟶ 𝒜.sch.left) [IsClosedImmersion i]
    (U : 𝒜.PointOf (PowerSeries.C.comp f)) (x : Spec (.of (PadicComplexInt p)) ⟶ X)
    (hx : x ≫ i = Spec.map (CommRingCat.ofHom v) ≫ (Additive.toMul (p ^ n • U)).left) :
    ∃ y : Spec (.of (TruncatedWittVector p 2 (truncPoly p N))) ⟶ X,
      y ≫ i = Spec.map (CommRingCat.ofHom (jetEval p τ N)) ≫
        (Additive.toMul (p ^ n • U)).left := by
  refine exists_factor_of_ker_le_on_chart i _ v _ ?_ x hx
  intro B _ u _ g hg b hb
  apply jetEval_eq_zero_of_coeff_dvd
  apply h _ hb
  intro j
  simpa only [Nat.cast_pow] using
    dvd_coeff_derivative_of_nsmul_point 𝒜 f (p ^ n) U u g hg b j

/-- A constant reduced jet of length `e` gives congruence with the constant coefficient
modulo `p`, when the parameter raised to the power `e` is divisible by `p`.
This is the last specialization in (eq:unrclose), draft §2, lines 407–416. -/
theorem specialize_arc_mod_p (τ : R →+* WittVector p F̄)
    (hτ : ∀ y, WittVector.constantCoeff (τ y) = 0 → (p : R) ∣ y)
    (v : PowerSeries R →+* PadicComplexInt p) {e : ℕ} (he : 0 < e)
    (hv : ‖(v PowerSeries.X : ℂ_[p])‖ ^ e ≤ (p : ℝ)⁻¹)
    (U : 𝒜.PointOf (PowerSeries.C.comp f)) (s : Spec (.of F̄) ⟶ 𝒜.sch.left)
    (hs : Spec.map (CommRingCat.ofHom
        ((wittZero p (truncPoly p e)).comp (jetEval p τ e))) ≫ (Additive.toMul U).left =
      Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p e))) ≫ s) :
    let q := Ideal.Quotient.mk (Ideal.span {(p : PadicComplexInt p)})
    let u := Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff) ≫ (Additive.toMul U).left
    Spec.map (CommRingCat.ofHom (WittVector.constantCoeff.comp τ)) ≫ u = s ∧
      Spec.map (CommRingCat.ofHom (q.comp v)) ≫ (Additive.toMul U).left =
        Spec.map (CommRingCat.ofHom ((q.comp v).comp PowerSeries.C)) ≫ u := by
  obtain ⟨h₀, hc⟩ := specialize_jetEval_constant p τ he (Additive.toMul U).left s hs
  dsimp only
  constructor
  · rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact h₀
  · conv_rhs =>
      rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
      arg 2
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    refine comp_eq_of_ker_le 𝒜.sch.hom _ _ ?_ _ _ ?_ hc
    · rw [Category.assoc, Over.w (Additive.toMul U)]
      change Spec.map (CommRingCat.ofHom (PowerSeries.C.comp f)) = _ ≫
        Spec.map (CommRingCat.ofHom (PowerSeries.C.comp f))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
    · intro G hG
      change Ideal.Quotient.mk _ (v G) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      apply dvd_eval_of_dvd_coeff p v e hv
      exact fun i hi ↦ hτ _ ((truncPoly_jetEval_eq_zero_iff p τ e G).mp hG i hi)

end SectionConjecture.LocalCover

namespace SectionConjecture.LocalCover

open AlgebraicGeometry CategoryTheory CpExt IsLocalRing

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [Algebra k ℂ_[p]]
  {A : SAV.AbVar k} (𝒜 : A.GoodModel (placeSubring p (algebraMap k ℂ_[p])))
  (hC : (PadicComplexInt p).comap (algebraMap k ℂ_[p]) = placeSubring p (algebraMap k ℂ_[p]))
  (ι : ResidueField (PadicComplexInt p) →+* AlgebraicClosure (ZMod p))

local notation "F̄" => AlgebraicClosure (ZMod p)

/-- A finite set of geometric specializations gives only finitely many possible reductions
in the residue field of `ℂ_p`. -/
theorem exists_finite_reductions (S : Finset (Spec (.of F̄) ⟶ 𝒜.sch.left)) :
    ∃ T : Finset (𝒜.PointOf (residueMap hC)), ∀ u : 𝒜.PointOf (residueMap hC),
      Spec.map (CommRingCat.ofHom ι) ≫ (Additive.toMul u).left ∈ S → u ∈ T := by
  let f (u : 𝒜.PointOf (residueMap hC)) :=
    Spec.map (CommRingCat.ofHom ι) ≫ (Additive.toMul u).left
  have hf : Function.Injective f :=
    fun _ _ h ↦ Additive.toMul.injective (Over.OverMorphism.ext (spec_comp_injective ι ι.injective h))
  have h := S.finite_toSet.preimage hf.injOn
  exact ⟨h.toFinset, fun u hu ↦ h.mem_toFinset.mpr hu⟩

/-- Specializing a constant first coordinate of the Witt jet to the uniformizer and to
zero gives the unramified point required in (eq:unrclose), draft §2, lines 400–416. -/
theorem exists_point_of_constant_jet (E : IntermediateField k ℂ_[p])
    (hE : ∀ x ∈ E, x ≠ 0 → ∃ m : ℤ, ‖x‖ = (p : ℝ) ^ m)
    (τ : intSubring p E →+* WittVector p F̄)
    (ht : WittVector.constantCoeff.comp τ =
      ι.comp ((residue (PadicComplexInt p)).comp (intSubringToPadicComplexInt p E)))
    (v : PowerSeries (intSubring p E) →+* PadicComplexInt p)
    (hv : v.comp PowerSeries.C = intSubringToPadicComplexInt p E)
    {e : ℕ} (he : 0 < e) (hπ : ‖(v PowerSeries.X : ℂ_[p])‖ ^ e ≤ (p : ℝ)⁻¹)
    (U : 𝒜.PointOf (PowerSeries.C.comp (integralMap (comap_intSubring p E))))
    (a : A.Point ℂ_[p])
    (ha : Spec.map (CommRingCat.ofHom v) ≫ (Additive.toMul U).left =
      (Additive.toMul ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint a))).left)
    (s : Spec (.of F̄) ⟶ 𝒜.sch.left)
    (hs : Spec.map (CommRingCat.ofHom
        ((wittZero p (truncPoly p e)).comp (jetEval p τ e))) ≫ (Additive.toMul U).left =
      Spec.map (CommRingCat.ofHom (algebraMap F̄ (truncPoly p e))) ≫ s) :
    ∃ u : A.Point E,
      Spec.map (CommRingCat.ofHom ι) ≫
        (Additive.toMul (𝒜.reduction hC (A.map E.val u))).left = s ∧
      𝒜.reductionMod hC (Ideal.span {(p : PadicComplexInt p)}) a =
        𝒜.reductionMod hC (Ideal.span {(p : PadicComplexInt p)}) (A.map E.val u) := by
  have hτ (y : intSubring p E) (hy : WittVector.constantCoeff (τ y) = 0) : (p : intSubring p E) ∣ y := by
    refine dvd_intSubring_of_residue_zero p E hE y (ι.injective ?_)
    rw [map_zero, ← hy]
    exact (RingHom.congr_fun ht y).symm
  obtain ⟨h₀, hc⟩ := specialize_arc_mod_p p 𝒜 _ τ hτ v he hπ U s hs
  let f := integralMap (comap_intSubring p E)
  have hcomp : PowerSeries.constantCoeff.comp (PowerSeries.C.comp f) = f := by
    ext1 x
    simp
  let b := 𝒜.pointMap PowerSeries.constantCoeff hcomp U
  obtain ⟨u, hu⟩ := 𝒜.bijective_genericPoint.surjective (𝒜.integralPointEquiv (comap_intSubring p E) b)
  have hnat := 𝒜.integralPoint_map (comap_intSubring p E) hC E.val
    (intSubringToPadicComplexInt p E) (fun _ ↦ rfl) u
  rw [hu, AddEquiv.symm_apply_apply] at hnat
  refine ⟨u, ?_, ?_⟩
  · rw [ht, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, CommRingCat.ofHom_comp,
      Spec.map_comp, Category.assoc] at h₀
    change Spec.map _ ≫ (Additive.toMul (𝒜.pointMap (residue _) rfl
      ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint (A.map E.val u))))).left = s
    rw [hnat]
    exact h₀
  · let q := Ideal.Quotient.mk (Ideal.span {(p : PadicComplexInt p)})
    change 𝒜.pointMap q rfl ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint a)) =
      𝒜.pointMap q rfl ((𝒜.integralPointEquiv hC).symm (𝒜.genericPoint (A.map E.val u)))
    rw [hnat]
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    rw [RingHom.comp_assoc, hv, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, ha,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc] at hc
    exact hc

end SectionConjecture.LocalCover
