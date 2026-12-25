import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.ValuativeLift
import SectionConjecture.PartI.AbelPoint
import SectionConjecture.PartI.MarkResiduePullback
import SectionConjecture.PartI.MarkedValuation
import SectionConjecture.PartI.SectionDescent

/-!
# Lifting a descended mark back to the original curve

In draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–173) the marks of the descended section over
a subfield `E ⊆ K` lift back to marks of the original section over `K`: "The `p`-tower over `F`
pulls back to the one over `K`. The lifted marks agree by uniqueness of compatible systems."

Let `Zu` be a mark at a finite place `u` of `E`, and `T : Ē_u → K̄_w` an `E`-embedding of local
algebraic closures (the extension of an `E`-embedding `θ : E_u → K_w` that `SAV.Lift.of θ` gives).
* `exists_lift_constants_twist`: on the constants, `T ∘ Zu.r ∘ e⁻¹` is the chosen embedding
  `K̄ → K̄_w` after an element of `Gal(Ē/E)`. A representative `a` of the descended section at
  that element removes the difference.
* `exists_mark_residue_pushforward`: `T ∘ Zu.r ∘ i`, for `i = a ∘ e⁻¹`, is a residue map over
  `K` on `i⁻¹(Zu.W)`. Automorphisms corresponding under `i` to decomposition elements of `Zu`
  are decomposition elements of the new residue map.
* `apply_constants_of_equivariant`: such a decomposition element acts on the constants as the
  local Galois element does.
* `conj_mul_inv_mem_closure_commutator`: conjugating a representative of the descended section
  by a representative of one of its values gives a representative modulo the closed commutator
  subgroup.
* `reduce_baseChange_eq_map_reduce`: reduction at the new residue map is `T` of the reduction at
  `Zu`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring AV
open scoped _root_.NumberField Pointwise

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
variable {E : IntermediateField ℚ K}
variable {L : Type} [Field L] [Algebra E L]
variable {φE : AlgebraicClosure E ≃ₐ[E] Kbar E L} {fw : GK E L → Pi1 E L}
variable {u : HeightOneSpectrum (𝓞 E)} {w : HeightOneSpectrum (𝓞 K)}

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **Alignment of a lifted mark on the constants** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–173: "The `p`-tower over `F` pulls back to the one over `K`. The lifted marks agree by
uniqueness of compatible systems"). Let `Zu` be a mark over `E` at `u`, `T : Ē_u → K̄_w` an
`E`-embedding, and `e : Ω_L ≃ Ω_F` an isomorphism extending the inclusion `E ⊆ K`. On the constants,
`T ∘ Zu.r ∘ e⁻¹` differs from the chosen embedding `K̄ → K̄_w` by an automorphism `ρ` over `E`
(`SAV.embeddings_differ`). A representative `a` of the descended section at `ρ` removes the
difference. -/
theorem exists_lift_constants_twist {fE : GK E L → Pi1 E L}
    (Zu : MarkedPlace φE fw (SAV.Place.finite u))
    (T : AlgebraicClosure (SAV.Place.finite u).Completion →ₐ[E]
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (e : Ω L ≃+* Ω F)
    (he : ∀ a : E, e (algebraMap L (Ω L) (algebraMap E L a)) = algebraMap K (Ω F) a)
    (hresE : ∀ g, pi1Res E L (fE g) = g) :
    ∃ a : Gal(Ω L / L), (a : Pi1 E L) = fE (res E L a) ∧
      ∀ c : Kbar K F, ∃ d : Kbar E L, a (e.symm c) = d ∧
        T (Zu.r (Zu.c d)) = ((SAV.Place.finite w).lift K).top (φ.symm c) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap E L).injective
  -- `e` is compatible with the inclusion `E → K`, so it maps constants to constants.
  have hbase (a : E) : e (algebraMap E (Ω L) a) = algebraMap K (Ω F) (a : K) := by
    rw [IsScalarTower.algebraMap_apply E L (Ω L), he]
  have hcomp : (algebraMap K (Ω F)).comp E.val.toRingHom =
      e.toRingHom.comp (algebraMap E (Ω L)) :=
    RingHom.ext fun a ↦ (hbase a).symm
  have hK (x : Kbar E L) : e (x : Ω L) ∈ Kbar K F :=
    mem_algebraicClosure_iff'.mpr
      (IsIntegral.map_of_comp_eq E.val.toRingHom e.toRingHom hcomp
        (mem_algebraicClosure_iff'.mp x.2))
  let i : Kbar E L →ₐ[E] Kbar K F :=
    { (e.toRingHom.comp (Kbar E L).val.toRingHom).codRestrict (Kbar K F) hK with
      commutes' := fun a ↦ Subtype.ext (hbase a) }
  -- The two embeddings `Ē → K̄_w` over `E`.
  let b : AlgebraicClosure E →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion :=
    (((SAV.Place.finite w).lift K).top.restrictScalars E).comp
      ((φ.symm.toAlgHom.restrictScalars E).comp (i.comp φE.toAlgHom))
  let a₀ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion :=
    T.comp ((SAV.Place.finite u).lift E).top
  obtain ⟨ρ, hρ⟩ := SAV.embeddings_differ a₀ b fun x ↦ by rw [AlgHom.commutes, AlgHom.commutes]
  -- Lift the descended section at `ρ`, transported through `φE`.
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (fE (φE.autCongr ρ))
  have hres : res E L a = φE.autCongr ρ :=
    (congrArg (pi1Res E L) ha).trans (hresE (φE.autCongr ρ))
  refine ⟨a, by rw [hres]; exact ha, fun c ↦ ?_⟩
  let c' : Kbar E L := ⟨e.symm c, symm_apply_mem_kbar e c⟩
  refine ⟨res E L a c', (res_apply_coe E L a c').symm, ?_⟩
  obtain ⟨x, hx⟩ := φE.surjective c'
  have h1 : res E L a c' = φE (ρ x) := by
    rw [hres, ← hx]
    change φE (ρ (φE.symm (φE x))) = _
    rw [φE.symm_apply_apply]
  have h2 : i (φE x) = c := Subtype.ext (by
    rw [hx]
    exact e.apply_symm_apply (c : Ω F))
  rw [h1, Zu.on_constants]
  have h3 := hρ x
  change T (((SAV.Place.finite u).lift E).top (ρ x)) =
    ((SAV.Place.finite w).lift K).top (φ.symm (i (φE x))) at h3
  rw [h3, h2]

/-- **Push-forward of a mark to the original curve** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–173: "The lifted marks agree by uniqueness of compatible systems"). Let `Zu` be a mark over
`E` at `u`, `T : Ē_u → K̄_w` an `E`-embedding, and `i : Ω_F ≃ Ω_L` an identification such that
`T ∘ Zu.r ∘ i` is the chosen embedding `K̄ → K̄_w` on the constants
(`exists_lift_constants_twist`). Then `T ∘ Zu.r ∘ i` on `i⁻¹(Zu.W)` is a residue map over `K`. An
automorphism over `F` that corresponds under `i` to a decomposition element of `Zu` acting on
residues through `h` lies in the new decomposition group, and acts on the new residues through
every `g` with `T ∘ h = g ∘ T`. -/
theorem exists_mark_residue_pushforward
    (Zu : MarkedPlace φE fw (SAV.Place.finite u))
    (T : AlgebraicClosure (SAV.Place.finite u).Completion →ₐ[E]
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (i : Ω F ≃+* Ω L)
    (htop : ∀ c : Kbar K F, ∃ d : Kbar E L, i c = d ∧
        T (Zu.r (Zu.c d)) = ((SAV.Place.finite w).lift K).top (φ.symm c)) :
    ∃ (W : ValuationSubring (Ω F)) (_ : Algebra K W) (_ : IsScalarTower K W (Ω F))
      (r : W →ₐ[K] AlgebraicClosure (SAV.Place.finite w).Completion)
      (c : Kbar K F →ₐ[K] W), (∀ x, (c x : Ω F) = x) ∧
      (∀ x, r (c (φ x)) = ((SAV.Place.finite w).lift K).top x) ∧
      ∃ hW : ∀ z : W, i z ∈ Zu.W, (∀ z : W, r z = T (Zu.r ⟨i z, hW z⟩)) ∧
      ∀ (g : SAV.GK (SAV.Place.finite w).Completion)
        (h : SAV.GK (SAV.Place.finite u).Completion),
        (∀ x, T (h x) = g (T x)) → ∀ τ : decompositionSubgroup L Zu.W,
        (∀ z, Zu.r (τ • z) = h (Zu.r z)) → ∀ σ : Gal(Ω F / F),
        (∀ x, i (σ x) = τ.val (i x)) → ∃ hσ : σ ∈ decompositionSubgroup F W,
          ∀ z : W, r ((⟨σ, hσ⟩ : decompositionSubgroup F W) • z) = g (r z) := by
  let V := Zu.W.comap i.toRingHom
  have hV (x : Kbar K F) : (x : Ω F) ∈ V := by
    obtain ⟨d, hd, -⟩ := htop x
    change i (x : Ω F) ∈ Zu.W
    rw [hd, ← Zu.coe_c d]
    exact (Zu.c d).property
  have hbase (x : K) : algebraMap K (Ω F) x ∈ V := hV (algebraMap K (Kbar K F) x)
  let alg : Algebra K V := ((algebraMap K (Ω F)).codRestrict V.toSubring hbase).toAlgebra
  let tower : IsScalarTower K V (Ω F) := .of_algebraMap_eq fun _ ↦ rfl
  let cV : Kbar K F →ₐ[K] V :=
    ⟨(Kbar K F).val.toRingHom.codRestrict V.toSubring hV, fun _ ↦ Subtype.ext rfl⟩
  let toZu : V →+* Zu.W :=
    (i.toRingHom.comp V.subtype).codRestrict Zu.W.toSubring fun z ↦ z.property
  let s₀ : V →+* AlgebraicClosure (SAV.Place.finite w).Completion :=
    T.toRingHom.comp (Zu.r.toRingHom.comp toZu)
  have hc (x : Kbar K F) : s₀ (cV x) = ((SAV.Place.finite w).lift K).top (φ.symm x) := by
    obtain ⟨d, hd, hr⟩ := htop x
    have hl : toZu (cV x) = Zu.c d := Subtype.ext (hd.trans (Zu.coe_c d).symm)
    change T (Zu.r (toZu (cV x))) = _
    rw [hl, hr]
  have hs (x : K) : s₀ (algebraMap K V x) =
      algebraMap K (AlgebraicClosure (SAV.Place.finite w).Completion) x :=
    calc
      s₀ (algebraMap K V x) = s₀ (cV (algebraMap K (Kbar K F) x)) := by rw [cV.commutes]
      _ = ((SAV.Place.finite w).lift K).top (φ.symm (algebraMap K (Kbar K F) x)) := hc _
      _ = algebraMap K _ x := by rw [AlgEquiv.commutes, AlgHom.commutes]
  let r : V →ₐ[K] AlgebraicClosure (SAV.Place.finite w).Completion := ⟨s₀, hs⟩
  refine ⟨V, alg, tower, r, cV, fun _ ↦ rfl, fun x ↦ ?_, fun z ↦ z.property, fun z ↦ rfl, ?_⟩
  · change s₀ (cV (φ x)) = _
    rw [hc, φ.symm_apply_apply]
  · intro g h hT τ hτ σ hσ
    have hstabZ : τ.val • Zu.W = Zu.W := MulAction.mem_stabilizer_iff.mp τ.property
    have hpres (x : Ω F) : σ x ∈ V ↔ x ∈ V := by
      change i (σ x) ∈ Zu.W ↔ i x ∈ Zu.W
      rw [hσ]
      simpa only [hstabZ, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := τ.val) (x := i x) (S := Zu.W))
    have hstab : σ ∈ decompositionSubgroup F V := by
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [mem_pointwise_smul_iff_inv_smul_mem]
      change (σ⁻¹ : Gal(Ω F / F)) x ∈ V ↔ x ∈ V
      simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (σ⁻¹ x)).symm
    refine ⟨hstab, fun z ↦ ?_⟩
    have hl : toZu ((⟨σ, hstab⟩ : decompositionSubgroup F V) • z) = τ • toZu z :=
      Subtype.ext (hσ (z : Ω F))
    change T (Zu.r (toZu ((⟨σ, hstab⟩ : decompositionSubgroup F V) • z))) =
      g (T (Zu.r (toZu z)))
    rw [hl, hτ, hT]

/-- **A lifted decomposition element acts on the constants through the local Galois element**
(draft Lemma 8.2, `lem:graph`, cutjoint.tex l.163–173). In the setting of
`exists_mark_residue_pushforward`, let `τ` be a decomposition element of `Zu` acting on residues
through `h`, with `T ∘ h = g ∘ T`. Then `τ` acts on `i(K̄)` as `g` acts on `K̄` through the chosen
embedding `K̄ → K̄_w`, since `T ∘ Zu.r` is injective on the constants. -/
theorem apply_constants_of_equivariant
    (Zu : MarkedPlace φE fw (SAV.Place.finite u))
    (T : AlgebraicClosure (SAV.Place.finite u).Completion →ₐ[E]
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (i : Ω F ≃+* Ω L)
    (htop : ∀ c : Kbar K F, ∃ d : Kbar E L, i c = d ∧
        T (Zu.r (Zu.c d)) = ((SAV.Place.finite w).lift K).top (φ.symm c))
    (g : SAV.GK (SAV.Place.finite w).Completion) (h : SAV.GK (SAV.Place.finite u).Completion)
    (hT : ∀ x, T (h x) = g (T x)) (τ : decompositionSubgroup L Zu.W)
    (hτ : ∀ z, Zu.r (τ • z) = h (Zu.r z)) (c : Kbar K F) :
    τ.val (i c) = i (φ.autCongr (((SAV.Place.finite w).lift K).res g) c) := by
  obtain ⟨d₁, hd₁, hr₁⟩ := htop c
  obtain ⟨d₂, hd₂, hr₂⟩ := htop (φ.autCongr (((SAV.Place.finite w).lift K).res g) c)
  -- `T ∘ Zu.r ∘ Zu.c` is injective on the constants.
  let ν : Kbar E L →+* AlgebraicClosure (SAV.Place.finite w).Completion :=
    T.toRingHom.comp (Zu.r.toRingHom.comp Zu.c.toRingHom)
  have hcτ : Zu.c (res E L τ.val d₁) = τ • Zu.c d₁ := by
    apply Subtype.ext
    change (Zu.c (res E L τ.val d₁) : Ω L) = τ.val (Zu.c d₁ : Ω L)
    rw [Zu.coe_c, Zu.coe_c]
    exact res_apply_coe _ _ τ.val d₁
  have hν : ν (res E L τ.val d₁) = ν d₂ := by
    change T (Zu.r (Zu.c (res E L τ.val d₁))) = T (Zu.r (Zu.c d₂))
    rw [hcτ, hτ, hT, hr₁, hr₂]
    change _ = ((SAV.Place.finite w).lift K).top
      (φ.symm (φ (((SAV.Place.finite w).lift K).res g (φ.symm c))))
    rw [φ.symm_apply_apply, ((SAV.Place.finite w).lift K).res_spec]
  rw [hd₁, hd₂, ← res_apply_coe E L τ.val d₁, ν.injective hν]

/-- **Conjugating a representative of the descended section** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.163–173). Let `N` be the closed commutator subgroup of the geometric fundamental
group, `a` a representative of a value of `fE`, and `t` a representative of `fE` modulo `N`.
Since `fE` is multiplicative modulo `N`, `a⁻¹ t a` represents `fE` modulo `N` as well. -/
theorem conj_mul_inv_mem_closure_commutator {fE : GK E L → Pi1 E L}
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure)
    (a : Gal(Ω L / L)) (ha : (a : Pi1 E L) = fE (res E L a)) (t : Gal(Ω L / L))
    (ht : (t : Pi1 E L) * (fE (res E L t))⁻¹ ∈
      (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure) :
    ((a⁻¹ * t * a : Gal(Ω L / L)) : Pi1 E L) * (fE (res E L (a⁻¹ * t * a)))⁻¹ ∈
      (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure := by
  -- The quotient of `π₁` by the closed geometric commutator subgroup.
  let N : Subgroup (Pi1 E L) :=
    (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure
  have hN : N.Normal := Subgroup.is_normal_topologicalClosure _
  let q : Pi1 E L →* Pi1 E L ⧸ N := QuotientGroup.mk' N
  have hq (x y : Pi1 E L) : x * y⁻¹ ∈ N ↔ q x = q y := by
    refine (QuotientGroup.eq_one_iff (N := N) (x * y⁻¹)).symm.trans ?_
    change q (x * y⁻¹) = 1 ↔ q x = q y
    rw [map_mul, map_inv, mul_inv_eq_one]
  -- Modulo this subgroup, `fE` is a homomorphism.
  have hmul (g h : GK E L) : q (fE (g * h)) = q (fE g) * q (fE h) :=
    ((hq (fE (g * h)) (fE g * fE h)).mp (hab g h)).trans (map_mul q (fE g) (fE h))
  let s : Gal(Ω L / L) →* Pi1 E L ⧸ N :=
    (MonoidHom.mk' (fun g : GK E L ↦ q (fE g)) hmul).comp (res E L)
  let p : Gal(Ω L / L) →* Pi1 E L ⧸ N := q.comp (QuotientGroup.mk' (inertiaKernel E L))
  have hs (x : Gal(Ω L / L)) : s x = q (fE (res E L x)) := rfl
  have hp (x : Gal(Ω L / L)) : p x = q (x : Pi1 E L) := rfl
  have hpt : p t = s t := by
    rw [hp, hs]
    exact (hq _ _).mp ht
  have hpa : p a = s a := by
    rw [hp, hs, ← ha]
  refine (hq _ _).mpr ?_
  rw [← hp, ← hs, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hpa, hpt]

/-- **Reduction at a pushed-forward residue map** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–173: "This gives a point over that completion of `F`, with the indicated section after
restriction"). Let `A` be an abelian variety over `E`, `r` a residue map over `K` on a valuation
subring `W` of `Ω_F`, and `r'` one over `E` on a valuation subring `W'` of `Ω_L`. Suppose that
`r = T ∘ r' ∘ ψ` for an `E`-embedding `ψ : Ω_F → Ω_L` with `ψ(W) ⊆ W'` and an `E`-embedding `T`
of the residue fields. Then the reduction at `r` of a point of `A_K` over `Ω_F` is `T` of the
reduction at `r'` of its image under `ψ`. -/
theorem reduce_baseChange_eq_map_reduce (A : SAV.AbVar E)
    {W : ValuationSubring (Ω F)} [Algebra K W] [IsScalarTower K W (Ω F)]
    {W' : ValuationSubring (Ω L)} [Algebra E W'] [IsScalarTower E W' (Ω L)]
    {C C' : Type} [Field C] [Algebra K C] [Field C'] [Algebra E C']
    (r : W →ₐ[K] C) (r' : W' →ₐ[E] C') (ψ : Ω F →ₐ[E] Ω L) (hψ : ∀ z : W, ψ z ∈ W')
    (T : C' →ₐ[E] C) (hr : ∀ z : W, r z = T (r' ⟨ψ z, hψ z⟩)) (x : A.Point (Ω F)) :
    PointKummer.reduce (A.baseChange K) r ((baseChangePointEquiv A (Ω F)).symm x) =
      (baseChangePointEquiv A C).symm (A.map T (PointKummer.reduce A r' (A.map ψ x))) := by
  -- A point over `W` of the base change, lifting `x`.
  obtain ⟨l, hl⟩ := exists_valuativeLift (K := K) W
    (Additive.toMul ((baseChangePointEquiv A (Ω F)).symm x))
  let z' : (A.baseChange K).Point W := Additive.ofMul l
  have hz' : (A.baseChange K).map (IsScalarTower.toAlgHom K W (Ω F)) z' =
      (baseChangePointEquiv A (Ω F)).symm x := congrArg Additive.ofMul hl
  rw [← hz', PointKummer.reduce_map_of_lift]
  apply (baseChangePointEquiv A C).injective
  rw [AddEquiv.apply_symm_apply, baseChangePointEquiv_map]
  have hx : A.map ((IsScalarTower.toAlgHom K W (Ω F)).restrictScalars E)
      (baseChangePointEquiv A W z') = x := by
    rw [← baseChangePointEquiv_map, hz', AddEquiv.apply_symm_apply]
  -- `ψ` restricts to an `E`-algebra map `W → W'`.
  let ψW : W →ₐ[E] Ω L := ψ.comp ((IsScalarTower.toAlgHom K W (Ω F)).restrictScalars E)
  let lψ : W →ₐ[E] W' :=
    { toRingHom := ψW.toRingHom.codRestrict W'.toSubring hψ
      commutes' := fun a ↦ Subtype.ext
        ((ψW.commutes a).trans (IsScalarTower.algebraMap_apply E W' (Ω L) a)) }
  have hcomp : (IsScalarTower.toAlgHom E W' (Ω L)).comp lψ =
      ψ.comp ((IsScalarTower.toAlgHom K W (Ω F)).restrictScalars E) := AlgHom.ext fun _ ↦ rfl
  have hT : (T.comp r').comp lψ = r.restrictScalars E := AlgHom.ext fun z ↦ (hr z).symm
  rw [← hx, ← A.map_comp ψ, ← hcomp, A.map_comp, PointKummer.reduce_map_of_lift,
    ← A.map_comp, ← A.map_comp, hT]

end SectionConjecture.PartI
