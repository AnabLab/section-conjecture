import SectionConjecture.PartI.CoverDescent
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.MarkedGraphs

/-!
# Residue maps for descended sections

In draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–167) a mark of the original section
gives a residue map on the descended curve. First correct the identification of algebraic
closures on constants using the descended section. Pull back the mark along the corrected
identification. Conjugation by the correction preserves the section modulo the closed
commutator subgroup of the geometric kernel.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain _root_.ValuationSubring
open scoped _root_.NumberField Pointwise

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
variable {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {f : GK K F → Pi1 K F}
variable {E : IntermediateField ℚ K}
variable {L : Type} [Field L] [Algebra E L]
variable {fE : GK E L → Pi1 E L}
variable {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 E)}

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **Alignment of a mark on the constants** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–167). Pull the residue map of a mark back along an identification `e` of the algebraic
closures. On the algebraic constants it differs from the chosen embedding by an automorphism
over `E`. A representative of the descended section at that automorphism, composed with `e`,
removes the difference. -/
theorem exists_mark_constants_twist
    (Z : MarkedPlace φ f (SAV.Place.finite v))
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (hD : ∀ a : E, D (algebraMap K (AlgebraicClosure (SAV.Place.finite v).Completion) a) =
      algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) a)
    (e : Ω L ≃+* Ω F)
    (he : ∀ a : E, e (algebraMap L (Ω L) (algebraMap E L a)) = algebraMap K (Ω F) a)
    (hresE : ∀ g, pi1Res E L (fE g) = g)
    (φE : AlgebraicClosure E ≃ₐ[E] Kbar E L) :
    ∃ a : Gal(Ω L / L), (a : Pi1 E L) = fE (res E L a) ∧
      ∀ x : AlgebraicClosure E, ∃ y : Kbar K F,
        e (a (φE x : Ω L)) = (y : Ω F) ∧
        D (Z.r (Z.c y)) = ((SAV.Place.finite w).lift E).top x := by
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
  let i : Kbar E L →+* Kbar K F :=
    (e.toRingHom.comp (Kbar E L).val.toRingHom).codRestrict (Kbar K F) hK
  have hi (a : E) : i (algebraMap E (Kbar E L) a) = algebraMap K (Kbar K F) (a : K) := by
    apply Subtype.ext
    change e (algebraMap E (Ω L) a) = algebraMap K (Ω F) (a : K)
    exact hbase a
  -- The pulled-back residue map on the constants, first as a ring homomorphism.
  let u : Kbar E L →+* AlgebraicClosure (SAV.Place.finite w).Completion :=
    D.toRingHom.comp (Z.r.toRingHom.comp (Z.c.toRingHom.comp i))
  have hu (a : E) : u (algebraMap E (Kbar E L) a) =
      algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) a := by
    change D (Z.r (Z.c (i (algebraMap E (Kbar E L) a)))) = _
    rw [hi, Z.c.commutes, Z.r.commutes]
    exact hD a
  let j : AlgebraicClosure E →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion :=
    ⟨u.comp φE.toAlgHom.toRingHom, fun a ↦ by
      change u (φE (algebraMap E (AlgebraicClosure E) a)) = _
      rw [φE.commutes]
      exact hu a⟩
  -- It differs from the chosen embedding by some `ρ` in the absolute Galois group of `E`.
  obtain ⟨ρ, hρ⟩ := SAV.embeddings_differ j ((SAV.Place.finite w).lift E).top
    (fun a ↦ (j.commutes a).trans (((SAV.Place.finite w).lift E).top.commutes a).symm)
  -- Lift the descended section at `ρ`, transported through `φE`.
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (fE (φE.autCongr ρ))
  have hres : res E L a = φE.autCongr ρ :=
    (congrArg (pi1Res E L) ha).trans (hresE (φE.autCongr ρ))
  have hact (x : AlgebraicClosure E) : a (φE x : Ω L) = (φE (ρ x) : Ω L) := by
    rw [← res_apply_coe E L a, hres]
    change (φE (ρ (φE.symm (φE x))) : Ω L) = (φE (ρ x) : Ω L)
    rw [φE.symm_apply_apply]
  refine ⟨a, ?_, fun x ↦ ⟨i (φE (ρ x)), ?_, ?_⟩⟩
  · rw [hres]
    exact ha
  · change e (a (φE x : Ω L)) = e (φE (ρ x) : Ω L)
    rw [hact]
  · change j (ρ x) = ((SAV.Place.finite w).lift E).top x
    exact hρ x

/-- **Pullback of a mark to the descended curve** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.163–167: "The marked points descend as well"). Let `Z` be a mark with maximal domain, let `i`
identify the algebraic closures of the two function fields, and let `D` identify those of the two
completions. Suppose that `D ∘ Z.r ∘ i` is the chosen embedding `Ē → Ē_w` on the constants. Then
`D ∘ Z.r ∘ i` on `i⁻¹(Z.W)` is a residue map over `E` with maximal domain. An automorphism that
corresponds under `i` to a decomposition element of `Z` lies in the new decomposition group, and
it acts on residues through the corresponding local automorphism. -/
theorem exists_mark_residue_pullback
    (Z : MarkedPlace φ f (SAV.Place.finite v)) (hZ : Z.HasMaximalDomain)
    (D : AlgebraicClosure (SAV.Place.finite v).Completion ≃+*
      AlgebraicClosure (SAV.Place.finite w).Completion)
    (i : Ω L ≃+* Ω F)
    (hi : ∀ a : E, i (algebraMap L (Ω L) (algebraMap E L a)) = algebraMap K (Ω F) a)
    (φE : AlgebraicClosure E ≃ₐ[E] Kbar E L)
    (htop : ∀ x : AlgebraicClosure E, ∃ y : Kbar K F,
        i (φE x : Ω L) = (y : Ω F) ∧
        D (Z.r (Z.c y)) = ((SAV.Place.finite w).lift E).top x) :
    ∃ (W : ValuationSubring (Ω L)) (_ : Algebra E W) (_ : IsScalarTower E W (Ω L))
      (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
      (c : Kbar E L →ₐ[E] W), (∀ x, (c x : Ω L) = x) ∧
      (∀ x, r (c (φE x)) = ((SAV.Place.finite w).lift E).top x) ∧
      (∀ z : W, r z ≠ 0 → (z : Ω L)⁻¹ ∈ W) ∧
      ∀ (g : SAV.GK (SAV.Place.finite w).Completion)
        (g' : SAV.GK (SAV.Place.finite v).Completion),
        (∀ x, D (g' x) = g (D x)) → ∀ u : decompositionSubgroup F Z.W,
        (∀ x, Z.r (u • x) = g' (Z.r x)) → ∀ τ : Gal(Ω L / L),
        (∀ x, i (τ x) = u.val (i x)) → ∃ hτ : τ ∈ decompositionSubgroup L W,
          ∀ z : W, r ((⟨τ, hτ⟩ : decompositionSubgroup L W) • z) = g (r z) := by
  let e : Ω L →+* Ω F := i.toRingHom
  let V := Z.W.comap e
  have hV (x : Kbar E L) : (x : Ω L) ∈ V := by
    obtain ⟨y, hy, -⟩ := htop (φE.symm x)
    rw [φE.apply_symm_apply] at hy
    change i (x : Ω L) ∈ Z.W
    rw [hy, ← Z.coe_c y]
    exact (Z.c y).property
  have hbase (x : E) : algebraMap E (Ω L) x ∈ V := by
    have h : (Z.c (algebraMap K (Kbar K F) (x : K)) : Ω F) ∈ Z.W := (Z.c _).property
    rw [Z.coe_c] at h
    change i (algebraMap E (Ω L) x) ∈ Z.W
    rw [IsScalarTower.algebraMap_apply E L (Ω L) x, hi]
    exact h
  let alg : Algebra E V := ((algebraMap E (Ω L)).codRestrict V.toSubring hbase).toAlgebra
  let tower : IsScalarTower E V (Ω L) := .of_algebraMap_eq fun _ ↦ rfl
  let cV : Kbar E L →ₐ[E] V :=
    ⟨(Kbar E L).val.toRingHom.codRestrict V.toSubring hV, fun _ ↦ Subtype.ext rfl⟩
  let liftToZ : V →+* Z.W := (e.comp V.subtype).codRestrict Z.W.toSubring fun z ↦ z.property
  let s₀ : V →+* AlgebraicClosure (SAV.Place.finite w).Completion :=
    D.toRingHom.comp (Z.r.toRingHom.comp liftToZ)
  have hc (x : AlgebraicClosure E) :
      s₀ (cV (φE x)) = ((SAV.Place.finite w).lift E).top x := by
    obtain ⟨y, hy, hr⟩ := htop x
    have hl : liftToZ (cV (φE x)) = Z.c y := Subtype.ext (hy.trans (Z.coe_c y).symm)
    change D (Z.r (liftToZ (cV (φE x)))) = ((SAV.Place.finite w).lift E).top x
    rw [hl, hr]
  have hs (x : E) : s₀ (algebraMap E V x) =
      algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) x :=
    calc
      s₀ (algebraMap E V x) = s₀ (cV (φE (algebraMap E (AlgebraicClosure E) x))) := by
        rw [φE.commutes, cV.commutes]
      _ = ((SAV.Place.finite w).lift E).top (algebraMap E (AlgebraicClosure E) x) := hc _
      _ = algebraMap E (AlgebraicClosure (SAV.Place.finite w).Completion) x :=
        ((SAV.Place.finite w).lift E).top.commutes x
  let r : V →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion := ⟨s₀, hs⟩
  refine ⟨V, alg, tower, r, cV, fun _ ↦ rfl, fun x ↦ hc x, ?_, ?_⟩
  · intro z hz
    have hn : Z.r (liftToZ z) ≠ 0 := by
      intro hzero
      apply hz
      change D (Z.r (liftToZ z)) = 0
      rw [hzero, map_zero]
    have hz' := hZ (liftToZ z) hn
    change e ((z : Ω L)⁻¹) ∈ Z.W
    rw [map_inv₀]
    exact hz'
  · intro g g' hD u hu τ hτ
    have hequiv (x : Ω L) : e (τ x) = u.val (e x) := hτ x
    have hstabZ : u.val • Z.W = Z.W := MulAction.mem_stabilizer_iff.mp u.property
    have hpres (x : Ω L) : τ x ∈ V ↔ x ∈ V := by
      change e (τ x) ∈ Z.W ↔ e x ∈ Z.W
      rw [hequiv]
      simpa only [hstabZ, AlgEquiv.smul_def] using
        (smul_mem_pointwise_smul_iff (g := u.val) (x := e x) (S := Z.W))
    have hstab : τ ∈ decompositionSubgroup L V := by
      apply MulAction.mem_stabilizer_iff.mpr
      ext x
      rw [mem_pointwise_smul_iff_inv_smul_mem]
      change (τ⁻¹ : Gal(Ω L / L)) x ∈ V ↔ x ∈ V
      simpa only [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] using (hpres (τ⁻¹ x)).symm
    refine ⟨hstab, fun z ↦ ?_⟩
    have hl : liftToZ ((⟨τ, hstab⟩ : decompositionSubgroup L V) • z) = u • liftToZ z :=
      Subtype.ext (hequiv (z : Ω L))
    change D (Z.r (liftToZ ((⟨τ, hstab⟩ : decompositionSubgroup L V) • z))) =
      g (D (Z.r (liftToZ z)))
    rw [hl, hu, hD]

/-- **Transport of a representative through a twisted identification** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.163–167: "The marked points descend as well. … with the indicated
section after restriction"). Let `e : Ω_L ≃ Ω_F` carry `L` into `F`, and let `fE` agree with `f`
through `e` modulo the closures of the geometric commutator subgroups. Let `a` represent a value
of `fE`, and `σ` a value of `f`. Then the conjugate `τ` of `σ` by `e ∘ a` represents a value of
`fE` modulo `closure ⁅Δ, Δ⁆`.

The conjugate `τ₀ = e⁻¹ σ e` represents `fE` by compatibility, and `τ = a⁻¹ τ₀ a`. Since `fE` is
multiplicative modulo `closure ⁅Δ, Δ⁆`, conjugation by `a` preserves this property. -/
theorem exists_twisted_section_lift
    (e : Ω L ≃+* Ω F)
    (he : ∀ x : L, ∃ y : F, e (algebraMap L (Ω L) x) = algebraMap F (Ω F) y)
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure)
    (hcompat : ∀ (σ : Gal(Ω F / F)) (τ : Gal(Ω L / L)), (∀ x, e (τ x) = σ (e x)) →
      ((σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
          (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure ↔
        (τ : Pi1 E L) * (fE (res E L τ))⁻¹ ∈
          (⁅(pi1Res E L).ker, (pi1Res E L).ker⁆ : Subgroup (Pi1 E L)).topologicalClosure))
    (a : Gal(Ω L / L)) (ha : (a : Pi1 E L) = fE (res E L a))
    (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) = f (res K F σ)) :
    ∃ τ : Gal(Ω L / L), (∀ x, e (a (τ x)) = σ (e (a x))) ∧
      (τ : Pi1 E L) * (fE (res E L τ))⁻¹ ∈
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
  -- The conjugate by `e` alone represents `fE`, by compatibility.
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : Gal(Ω L / L), ∀ x, e (τ₀ x) = σ (e x) :=
    ⟨conjGal e he σ, apply_conjGal e he σ⟩
  have hσN : (σ : Pi1 K F) * (f (res K F σ))⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
    rw [← hσ, mul_inv_cancel]
    exact Subgroup.one_mem _
  have hsτ : p τ₀ = s τ₀ := by
    rw [hp, hs]
    exact (hq (τ₀ : Pi1 E L) (fE (res E L τ₀))).mp ((hcompat σ τ₀ hτ₀).mp hσN)
  have hsa : p a = s a := by
    rw [hp, hs, ← ha]
  -- Conjugate by `a`.
  refine ⟨a⁻¹ * τ₀ * a, fun x ↦ ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    exact hτ₀ (a x)
  · refine (hq ((a⁻¹ * τ₀ * a : Gal(Ω L / L)) : Pi1 E L)
      (fE (res E L (a⁻¹ * τ₀ * a)))).mpr ?_
    rw [← hp, ← hs, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hsa, hsτ]

end SectionConjecture.PartI
