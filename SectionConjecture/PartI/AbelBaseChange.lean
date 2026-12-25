import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.AbelGraph
import SectionConjecture.PartI.MarkedExtension
import SectionConjecture.PartI.MarkedComparison
import SectionConjecture.PartI.MarkedCompositum
import SectionConjecture.PartI.MarkedConjugation
import SectionConjecture.PartI.MarkedLocalComparison
import SectionConjecture.PartI.MarkedSupport
import SectionConjecture.PartI.MarkedTuple
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.PointField
import SectionConjecture.PartI.ResidueConjugacy

/-!
# The graph test over a field of definition

Lemma 8.2 (`lem:graph`) of the draft tests a graph condition by two Abel maps over a Galois
field of definition `L`. Work on the compositum `E` of the function field with the image of
`L`. Both maps take the same generic value, the Abel map based at a rational point. The two sides
carry the base changes of the section and of its marks along the two embeddings of `L` that the
graph relates.

The inputs are the base change of the marks, the injectivity of the based Abel map on
specializations, and the comparison of residue graphs on the constants and on the function
field. The first two are stated for any embedding of `L`, so that the point test can use them.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField TensorProduct

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- Pulling a marked graph back along `σ` amounts to taking the comap of the valuation ring
and precomposing its residue map. Maximality of the domain is preserved. -/
private theorem exists_residue_map_of_twist {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {p : Nat.Primes} {G : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F) :
    ∃ (W : ValuationSubring (Ω F)) (r : W →+* Qpbar p),
      (∀ a : W, r a ≠ 0 → (a.val)⁻¹ ∈ W) ∧ ∀ x z,
      (σ x, z) ∈ G ↔ x ∈ geomField K F ∧ ∃ hx : x ∈ W, r ⟨x, hx⟩ = z := by
  obtain ⟨w, Z, τ, β, hZ, _, rfl⟩ := hG
  let j := τ.toRingHom.comp σ.toRingHom
  let W := Z.W.comap j
  let i : W →+* Z.W := (j.comp W.subtype).codRestrict Z.W.toSubring fun x ↦ x.property
  refine ⟨W, β.comp (Z.r.toRingHom.comp i), ?_, fun x z ↦ ?_⟩
  · intro a ha
    change j a.val⁻¹ ∈ Z.W
    rw [map_inv₀]
    apply hZ (i a)
    exact fun h0 ↦ ha ((congrArg β h0).trans (map_zero β))
  · unfold twistedMarkedGraph
    simp only [Set.mem_ofPred_eq, ← hσ x]
    rfl

/-- **Comparison of constants** (draft §8, `lem:graph`, first paragraph, for a graph
condition). Pull a marked residue graph back along an automorphism preserving the geometric
function field. If it agrees with another marked residue graph on the constants and on the
original function field, the two graphs are equal.

Conjugacy over the original function field gives an automorphism carrying one residue map
to the other. Agreement on constants makes it fix the whole geometric function field. -/
theorem prodMap_preimage_eq_of_agree {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} {p : Nat.Primes} {G H : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p) (hH : H ∈ markedResidueGraphs φ f p)
    (σ : RingAut (Ω F)) (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (e : Kbar K F →+* Qpbar p) (hGe : ∀ a : Kbar K F, ((a : Ω F), e a) ∈ G)
    (hHe : ∀ a : Kbar K F, ((a : Ω F), e (restrictKbar σ a)) ∈ H)
    (hbase : ∀ (x : F) (z : Qpbar p),
      (σ (algebraMap F (Ω F) x), z) ∈ G ↔ (algebraMap F (Ω F) x, z) ∈ H) :
    (Prod.map σ id) ⁻¹' G = H := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨W, r, hr, hW⟩ := exists_residue_map_of_twist hG σ hσ
  obtain ⟨V, s, hs, hV⟩ := exists_residue_map_of_twist hH (RingEquiv.refl _) (fun _ ↦ Iff.rfl)
  change ∀ x z, (x, z) ∈ H ↔ x ∈ geomField K F ∧ ∃ hx : x ∈ V, s ⟨x, hx⟩ = z at hV
  obtain ⟨τ, hτ⟩ := exists_conjugate_residue_maps (E := F) W V r s hr hs (by
    intro x z
    have hx : algebraMap F (Ω F) x ∈ geomField K F :=
      (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ geomField K F) ⟨x, rfl⟩
    simpa only [hW, hV, hx, true_and] using hbase x z)
  -- Both maps evaluate constants by the same embedding, so τ fixes the constants.
  have hfix : geomField K F ≤ τ.toRingHom.eqLocusField (RingHom.id _) := by
    refine sup_le ?_ ?_
    · intro a ha
      let c : Kbar K F := ⟨a, ha⟩
      let d := res K F τ c
      have hd : (d : Ω F) = τ a := res_apply_coe K F τ c
      have hc := ((hW a _).mp (hGe (restrictKbar σ c))).2
      obtain ⟨ht, ht'⟩ := (hτ a _).mp hc
      have h := hHe d
      rw [hd] at h
      obtain ⟨_, he⟩ := ((hV _ _).mp h).2
      have hdc : d = c := (restrictKbar σ).injective (e.injective (he.symm.trans ht'))
      exact hd.symm.trans (congrArg Subtype.val hdc)
    · rintro _ ⟨x, rfl⟩
      exact τ.commutes x
  ext ⟨x, z⟩
  change (σ x, z) ∈ G ↔ (x, z) ∈ H
  rw [hW, hV]
  refine and_congr_right fun hx ↦ ?_
  have htx : τ x = x := hfix hx
  simpa only [htx] using hτ x z

variable {L : Type} [Field L] [NumberField L]

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra in
set_option maxHeartbeats 400000 in
/-- **Marks do not depend on the comparison of algebraic closures** (draft §8, `sec:joint`,
first paragraph, where the marks are the points of the local sections; local injectivity as in
the proof of `lem:avoid`, cutjoint.tex l.45–48: "The full local Kummer map is injective over a
local field"). Two marked residue graphs at `p`, for comparisons `φ` and `φ'` of algebraic
closures, that take the same values `e` on the algebraic constants are equal.

For each geometric function choose a finite extension containing its coefficients
over which the curve has a rational place. Pull both marks back to this field, with
a common embedding of the algebraic constants into the local algebraic closure.
Their local actions then agree modulo the closed geometric commutator. Local Kummer
injectivity gives equality of the Abel reductions, which detects both the domain
and the value of each residue map on the chosen function. -/
theorem markedResidueGraphs_eq_of_constants (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) {f : GK K F → Pi1 K F}
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    {φ φ' : AlgebraicClosure K ≃ₐ[K] Kbar K F} {p : ℕ} [Fact p.Prime]
    {e : Kbar K F →+* Qpbar p} {G G' : Set (Ω F × Qpbar p)}
    (hG : G ∈ markedResidueGraphs φ f p) (hG' : G' ∈ markedResidueGraphs φ' f p)
    (he : ∀ a : Kbar K F, ((a : Ω F), e a) ∈ G) (he' : ∀ a : Kbar K F, ((a : Ω F), e a) ∈ G') :
    G = G' := by
  have hdom {ψ : AlgebraicClosure K ≃ₐ[K] Kbar K F} {H : Set (Ω F × Qpbar p)}
      (h : H ∈ markedResidueGraphs ψ f p) (x : Ω F) (z : Qpbar p) (hm : (x, z) ∈ H) :
      x ∈ geomField K F := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact hm.1
  ext ⟨x, z⟩
  by_cases hx : x ∈ geomField K F
  · obtain ⟨L, _, _, j, i, hj, B, ⟨y, hxy⟩, P, hP⟩ :=
      exists_markedConstantExtension_of_mem_geomField hF hx
    obtain ⟨A, a, hA⟩ := exists_abel_graph B.curve (by rw [B.genus_eq]; omega) hP
    obtain ⟨w, -, β, hβ, hβe⟩ := exists_compatibleLocalEmbedding i ⟨p, Fact.out⟩ e
    obtain ⟨d, hd, hδ⟩ := B.exists_constants_map e β hβ hβe
    obtain ⟨fL, hfL⟩ := B.exists_lift_map hres
    obtain ⟨V, _, _, r, c, hm, hc, hr, hgraph, hl⟩ :=
      B.exists_comparable_mark j hj hres hab hfL e β hβ hβe d hd hG he
    obtain ⟨V', _, _, r', c', hm', hc', hr', hgraph', hl'⟩ :=
      B.exists_comparable_mark j hj hres hab hfL e β hβ hβe d hd hG' he'
    have hred : PointKummer.reduce A r (A.map
        (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) a) =
        PointKummer.reduce A r' (A.map
          (IsScalarTower.toAlgHom L B.fieldType (Ω B.fieldType)) a) := by
      refine PointKummer.eq_reduce_of_mod_commutator A a r r' c c' hc hc'
        (fun b ↦ (hr b).symm.trans (hr' b)) (pi1Res L B.fieldType).ker
        (fun _ h ↦ h) (fun s ↦ ?_) (AV.Local.eq_zero_of_forall_nsmul_local (G := A))
      obtain ⟨δ, hs⟩ := hδ s
      obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (fL δ)
      obtain ⟨τ, hτ, ht⟩ := hl s δ hs σ hσ
      obtain ⟨τ', hτ', ht'⟩ := hl' s δ hs σ hσ
      refine ⟨τ, τ', ?_, ht, ht'⟩
      let N := (⁅(pi1Res L B.fieldType).ker, (pi1Res L B.fieldType).ker⁆ :
        Subgroup (Pi1 L B.fieldType)).topologicalClosure
      let q := QuotientGroup.mk' (inertiaKernel L B.fieldType)
      have h := N.mul_mem (N.inv_mem hτ) hτ'
      change (q (σ * τ.val⁻¹))⁻¹ * q (σ * τ'.val⁻¹) ∈ N at h
      rw [← map_inv, ← map_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h
      exact h
    obtain ⟨t, rfl⟩ := surjective_of_isIntegralLocalEmbedding hβ z
    rw [hgraph hx hxy, hgraph' hx hxy]
    simpa only [β.injective.eq_iff] using (hA V V' _ r r' hm hm').mp hred y t
  · exact iff_of_false (fun h ↦ hx (hdom hG x z h)) (fun h ↦ hx (hdom hG' x z h))

attribute [local instance] MarkedConstantExtension.field MarkedConstantExtension.algebra in
/-- **A mark of the restricted section from a mark of `f`** (draft §8, `sec:joint`, first
paragraph: "by base extension along each embedding"; `lem:graph`, proof, l.115–116: "the marks all
come by base extension"). Let `E` be the function field of the curve over `L`, embedded by `κ`
onto the compositum of `F` with the image of `L`, and restrict the section to the absolute Galois
group of that image. At a place `w` of `L` over an odd prime, for embeddings of the constants
compatible with `w`, some comparison `φ'` of algebraic closures has a marked residue graph with
those constants which a mark of the restricted section at `w` with maximal domain has on `E`.

Identify `Gal(Ω/E)` with the automorphisms over `F` fixing the image of `L`, and the arithmetic
fundamental groups compatibly, as `MarkedConstantExtension` does for its own model of the
compositum; restrict the section with `exists_abelian_section_lift`. Choose `φ'` so that the
decomposition group at `w` maps into the one at the place `v` of `K` below `w`. Pull a mark of
`f` for `φ'` at `v` with maximal domain (`hmk`, `MarkedPlace.exists_maximalDomain`) back as in
`MarkedConstantExtension.exists_pullback_residue`; its decomposition lifts restrict exactly. A
twist over `F` fixing the image of `L` aligns the constants with `e`. -/
theorem exists_baseChange_marks_of_comparison (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (hmk : ∀ (φ' : AlgebraicClosure K ≃ₐ[K] Kbar K F) (w : HeightOneSpectrum (𝓞 K)),
      Nonempty (MarkedPlace φ' f (SAV.Place.finite w)))
    (i₀ : L →+* Kbar K F) (hK : ∀ a : K, ∃ t : L, i₀ t = algebraMap K (Kbar K F) a)
    (E : Type) [Field E] [Algebra L E] (κ : E →+* Ω F)
    (hκ : ∀ t : L, κ (algebraMap L E t) = (i₀ t : Ω F))
    (hE : κ.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₀).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange) :
    ∃ (φE : AlgebraicClosure L ≃ₐ[L] Kbar L E) (fE : GK L E → Pi1 L E),
      Continuous fE ∧ (∀ g, pi1Res L E (fE g) = g) ∧
      (∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
        (⁅(pi1Res L E).ker, (pi1Res L E).ker⁆ : Subgroup (Pi1 L E)).topologicalClosure) ∧
      ∀ (p : Nat.Primes), Odd p.val → ∀ w : HeightOneSpectrum (𝓞 L),
        ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
        ∀ (e : Kbar K F →+* Qpbar p)
          (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
          IsIntegralLocalEmbedding w β →
          (∀ t : L, e (i₀ t) = β (algebraMap (SAV.Place.finite w).Completion _
            (algebraMap L (SAV.Place.finite w).Completion t))) →
          ∃ (φ' : AlgebraicClosure K ≃ₐ[K] Kbar K F), ∃ G ∈ markedResidueGraphs φ' f p,
            (∀ a : Kbar K F, ((a : Ω F), e a) ∈ G) ∧
            ∃ Z : MarkedPlace φE fE (SAV.Place.finite w), Z.HasMaximalDomain ∧
              ∀ (y : E) (z : Qpbar p), (κ y, z) ∈ G ↔
                ∃ h : algebraMap E (Ω E) y ∈ Z.W, β (Z.r ⟨_, h⟩) = z := by
  apply markedConstantExtension_induction hF i₀ hK κ hκ hE
  intro j hj B
  obtain ⟨fL, hcL, hrL, haL, hfL⟩ :=
    exists_abelian_section_lift B.γ B.γ_injective B.γ_continuous B.ι B.ι_injective
      B.ι_commutes B.ι_geometric B.ι_range f hcont hres hab
  let φL := IsAlgClosure.equiv L (AlgebraicClosure L) (Kbar L B.fieldType)
  refine ⟨φL, fL, hcL, hrL, haL, fun p _ w _ e β hβ hβe ↦ ?_⟩
  obtain ⟨v, φ, β₀, D, hβ₀, hβD, hφ, hg⟩ :=
    exists_local_comparison_of_markedExtension i₀ B j hj φL p w β hβ
  obtain ⟨Z⟩ := hmk φ v
  obtain ⟨Z, hZ⟩ := Z.exists_maximalDomain
  obtain ⟨T, hT, he, hr⟩ := B.exists_pullback_mark Z hZ hfL D hφ hg
  obtain ⟨G, hG, hconst, hgraph⟩ :=
    exists_markedResidueGraph_of_pullback i₀ B p Z T hZ D β₀ β hβ₀ hβD he hr e hβe
  exact ⟨φ, G, hG, hconst, T, hT, hgraph⟩

/-- **Base change of the section and of its marks** (draft §8, `sec:joint`, first paragraph:
"Over a common finite field of definition of the embeddings of `K` the family of points gives a
tuple on `X` at every permitted place of that field, by base extension along each embedding").
Let `E` be the function field of the curve over `L`, embedded by `κ` onto the compositum of
`F` with the image of `L`. Restrict the section to the absolute Galois group of that image. At a
place `w` of `L` over an odd prime, take a marked residue graph whose constants are embedded
compatibly with `w`. Some mark of the restricted section at `w` has the same residue graph on
`E`.

The mark comes from a mark of `f` for a suitable comparison of algebraic closures. Its local
point does not depend on that comparison, by local injectivity on abelianized point classes.
For the point test, `Main` builds the restricted section and its marks with maximal domain
(`exists_marked_section_extension`, `MarkedConstantExtension.exists_maximal_markedPlace`), and
`MarkedConstantExtension.exists_aligned_reduction` compares their reductions with a twisted
graph. This needs further decomposition. -/
theorem exists_baseChange_marks (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (f : GK K F → Pi1 K F) (hcont : Continuous f)
    (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (hmk : ∀ (φ' : AlgebraicClosure K ≃ₐ[K] Kbar K F) (w : HeightOneSpectrum (𝓞 K)),
      Nonempty (MarkedPlace φ' f (SAV.Place.finite w)))
    (i₀ : L →+* Kbar K F) (hK : ∀ a : K, ∃ t : L, i₀ t = algebraMap K (Kbar K F) a)
    (E : Type) [Field E] [Algebra L E] (κ : E →+* Ω F)
    (hκ : ∀ t : L, κ (algebraMap L E t) = (i₀ t : Ω F))
    (hE : κ.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₀).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange) :
    ∃ (φE : AlgebraicClosure L ≃ₐ[L] Kbar L E) (fE : GK L E → Pi1 L E),
      Continuous fE ∧ (∀ g, pi1Res L E (fE g) = g) ∧
      (∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
        (⁅(pi1Res L E).ker, (pi1Res L E).ker⁆ : Subgroup (Pi1 L E)).topologicalClosure) ∧
      ∀ (p : Nat.Primes), Odd p.val → ∀ w : HeightOneSpectrum (𝓞 L),
        ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
        ∀ (e : Kbar K F →+* Qpbar p)
          (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p),
          IsIntegralLocalEmbedding w β →
          (∀ t : L, e (i₀ t) = β (algebraMap (SAV.Place.finite w).Completion _
            (algebraMap L (SAV.Place.finite w).Completion t))) →
          ∀ G ∈ markedResidueGraphs φ f p, (∀ a : Kbar K F, ((a : Ω F), e a) ∈ G) →
            ∃ Z : MarkedPlace φE fE (SAV.Place.finite w), Z.HasMaximalDomain ∧
              ∀ (y : E) (z : Qpbar p), (κ y, z) ∈ G ↔
                ∃ h : algebraMap E (Ω E) y ∈ Z.W, β (Z.r ⟨_, h⟩) = z := by
  obtain ⟨φE, fE, hcE, hrE, haE, hmE⟩ := exists_baseChange_marks_of_comparison hF f hcont hres
    hab hmk i₀ hK E κ hκ hE
  refine ⟨φE, fE, hcE, hrE, haE, fun p hp w hw e β hβ hc G hG hGe ↦ ?_⟩
  obtain ⟨φ', G', hG', hG'e, Z, hZ, hZG⟩ := hmE p hp w hw e β hβ hc
  obtain rfl := markedResidueGraphs_eq_of_constants ci hF hg hres hab hG hG' hGe hG'e
  exact ⟨Z, hZ, hZG⟩

/-- **The based Abel map detects residue graphs** (draft §8, `lem:graph`, first paragraph:
"A graph condition is an abelian test by the Abel difference on the target curve"). Let `E` be
the function field of the curve over `L`, embedded by `κ` onto the compositum of `F` with the
image of `L`. The place `W` gives a rational point. Evaluate the Abel map based at it on the
generic point. Two specializations of this value, along evaluations with maximal domains, are
equal exactly when the evaluations have the same domain and the same values on `E`.

The Abel map of a curve of positive genus based at a rational point is a closed immersion
(Milne, *Jacobian Varieties*, Proposition 2.3). An evaluation with maximal domain determines a
point of the curve, which has the same domain and values on `E`. The based Abel map of
`SmoothProjCurve.exists_abel_injective` separates points over every field, and
`PointKummer.reduce_map_of_lift` computes reductions of points given over the valuation ring.
This needs further decomposition. -/
theorem exists_abel_embedding (ci : ClassicalInputs) (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (i₀ : L →+* Kbar K F) (E : Type) [Field E] [Algebra L E]
    (κ : E →+* Ω F) (hκ : ∀ t : L, κ (algebraMap L E t) = (i₀ t : Ω F))
    (hE : κ.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₀).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i₀) :
    ∃ (A : SAV.AbVar L) (a : A.Point E),
      ∀ (W₁ W₂ : ValuationSubring (Ω E)) [Algebra L W₁] [IsScalarTower L W₁ (Ω E)]
        [Algebra L W₂] [IsScalarTower L W₂ (Ω E)] (R : Type) [Field R] [Algebra L R]
        (r₁ : W₁ →ₐ[L] R) (r₂ : W₂ →ₐ[L] R),
        (∀ z, r₁ z ≠ 0 → (z : Ω E)⁻¹ ∈ W₁) → (∀ z, r₂ z ≠ 0 → (z : Ω E)⁻¹ ∈ W₂) →
          (PointKummer.reduce A r₁ (A.map (IsScalarTower.toAlgHom L E (Ω E)) a) =
              PointKummer.reduce A r₂ (A.map (IsScalarTower.toAlgHom L E (Ω E)) a) ↔
            ∀ (y : E) (z : R), (∃ h : algebraMap E (Ω E) y ∈ W₁, r₁ ⟨_, h⟩ = z) ↔
              ∃ h : algebraMap E (Ω E) y ∈ W₂, r₂ ⟨_, h⟩ = z) := by
  obtain ⟨hWc, hWn, hWres⟩ := hW
  let M := ((Kbar K F).val.toRingHom.comp i₀).fieldRange
  -- The rational point is a constant there, so the constants of `K` lie in the image of `L`.
  have hKM (a : K) : ∃ t : L, i₀ t = algebraMap K (Kbar K F) a := by
    let c : Kbar K F := algebraMap K (Kbar K F) a
    have hy : algebraMap F (Ω F) (algebraMap K F a) = (c : Ω F) :=
      (IsScalarTower.algebraMap_apply K F (Ω F) a).symm
    have hmem : (c : Ω F) ∈ M ⊔ (algebraMap F (Ω F)).fieldRange :=
      (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ M ⊔ _) ⟨algebraMap K F a, hy⟩
    obtain ⟨d, hd⟩ := hWres _ hmem (hWc c)
    obtain ⟨t, ht⟩ := d.property
    refine ⟨t, Subtype.ext ?_⟩
    change ((i₀ t : Kbar K F) : Ω F) = c
    by_contra hne
    let v : Kbar K F := c - i₀ t
    have hv : (v : Ω F) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hunit : IsUnit (⟨v, hWc v⟩ : W) := isUnit_iff_exists_inv.mpr
      ⟨⟨(v : Ω F)⁻¹, hWc v⁻¹⟩, Subtype.ext (mul_inv_cancel₀ hv)⟩
    have h1 : W.valuation (v : Ω F) = 1 := (W.valuation_eq_one_iff _).mp hunit
    have hdv : (c : Ω F) - (d : Ω F) = (v : Ω F) := by
      rw [← ht]
      rfl
    rw [hdv, h1] at hd
    exact lt_irrefl _ hd
  choose u hu using hKM
  let jK : K →+* L :=
    { toFun := u
      map_one' := i₀.injective (by rw [hu, map_one, map_one])
      map_mul' := fun a b ↦ i₀.injective (by rw [hu, map_mul, map_mul, hu, hu])
      map_zero' := i₀.injective (by rw [hu, map_zero, map_zero])
      map_add' := fun a b ↦ i₀.injective (by rw [hu, map_add, map_add, hu, hu]) }
  have hjK (a : K) : i₀ (jK a) = algebraMap K (Kbar K F) a := hu a
  have hrange (x : F) : algebraMap F (Ω F) x ∈ κ.fieldRange := by
    rw [hE]
    exact (le_sup_right : (algebraMap F (Ω F)).fieldRange ≤ M ⊔ _) ⟨x, rfl⟩
  -- `E` is the extension of constants of `F` from `K` to `L`.
  have hcurve : IsCurveFunctionField L E ∧ genus L E = genus K F := by
    let : Algebra K L := jK.toAlgebra
    let : Algebra K E := ((algebraMap L E).comp jK).toAlgebra
    have : IsScalarTower K L E := .of_algebraMap_eq fun _ ↦ rfl
    let : Algebra L (Kbar K F) := i₀.toAlgebra
    have : IsScalarTower K L (Kbar K F) := .of_algebraMap_eq fun a ↦ (hjK a).symm
    have : Algebra.IsAlgebraic K L := ⟨fun a ↦
      (isAlgebraic_algebraMap_iff i₀.injective).mp (Algebra.IsAlgebraic.isAlgebraic (i₀ a))⟩
    let κr : E ≃+* κ.fieldRange := κ.rangeRestrictFieldEquiv
    let φ₀ : F →+* E :=
      κr.symm.toRingHom.comp ((algebraMap F (Ω F)).codRestrict κ.fieldRange hrange)
    have hφ (x : F) : κ (φ₀ x) = algebraMap F (Ω F) x :=
      κ.rangeRestrictFieldEquiv_apply_symm_apply ⟨_, hrange x⟩
    let φ : F →ₐ[K] E :=
      { φ₀ with
        commutes' := fun a ↦ κ.injective (by
          change κ (φ₀ (algebraMap K F a)) = κ (algebraMap L E (jK a))
          rw [hφ, hκ, hjK]
          exact IsScalarTower.algebraMap_apply K F (Ω F) a |>.symm) }
    let μ : L ⊗[K] F →ₐ[L] E :=
      Algebra.TensorProduct.lift (Algebra.ofId L E) φ (fun _ _ ↦ mul_comm _ _)
    have hμ (x : F) : μ ((1 : L) ⊗ₜ[K] x) = φ x :=
      (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul])
    let : Algebra (L ⊗[K] F) E := μ.toAlgebra
    have : IsScalarTower L (L ⊗[K] F) E := .of_algebraMap_eq fun x ↦ (μ.commutes x).symm
    have : IsDomain (L ⊗[K] F) := ConstantExtension.tensor_domain L hF
    let : Field (L ⊗[K] F) := (Algebra.TensorProduct.isField_of_isAlgebraic K L F
      (Or.inl (inferInstance : Algebra.IsAlgebraic K L))).toField
    have hsurj : Function.Surjective μ := by
      intro y
      let S : Subfield E := μ.toRingHom.fieldRange
      have hle : M ⊔ (algebraMap F (Ω F)).fieldRange ≤ S.map κ := by
        refine sup_le ?_ ?_
        · rintro _ ⟨t, rfl⟩
          exact Subfield.mem_map.mpr ⟨algebraMap L E t,
            RingHom.mem_fieldRange.mpr ⟨algebraMap L (L ⊗[K] F) t, μ.commutes t⟩, hκ t⟩
        · rintro _ ⟨x, rfl⟩
          exact Subfield.mem_map.mpr ⟨φ x, RingHom.mem_fieldRange.mpr ⟨_, hμ x⟩, hφ x⟩
      have hy : κ y ∈ M ⊔ (algebraMap F (Ω F)).fieldRange := by
        rw [← hE]
        exact ⟨y, rfl⟩
      obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp (hle hy)
      obtain ⟨w, rfl⟩ := RingHom.mem_fieldRange.mp hz
      exact ⟨w, κ.injective hzy⟩
    have : IsFractionRing (L ⊗[K] F) E := IsFractionRing.of_algEquiv
      (AlgEquiv.ofBijective (Algebra.ofId (L ⊗[K] F) E) ⟨μ.injective, hsurj⟩)
    have hC : IsCurveFunctionField L E := ConstantExtension.curve hF E
    exact ⟨hC, ConstantExtension.genus_eq hF hC⟩
  obtain ⟨hC, hgenus⟩ := hcurve
  -- The place `W` restricts to a rational place of `E`.
  obtain ⟨P, hP, -, -⟩ := exists_rational_place_of_residue hC κ W
    (fun a ↦ by
      rw [hκ]
      exact hWc (i₀ a))
    (by
      obtain ⟨x, hx⟩ := hWn
      obtain ⟨y, hy⟩ := hrange x
      exact ⟨y, hy ▸ hx⟩)
    (fun x hx ↦ by
      have hx' : κ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange := by
        rw [← hE]
        exact ⟨x, rfl⟩
      obtain ⟨d, hd⟩ := hWres (κ x) hx' hx
      obtain ⟨t, ht⟩ := d.property
      refine ⟨t, ?_⟩
      rw [hκ]
      exact (congrArg (fun z ↦ W.valuation (κ x - z)) ht).trans_lt hd)
  exact exists_abel_graph hC (by omega) hP

/-- **Two Abel maps on an isomorphism graph** (draft §8, `lem:graph`, first paragraph). Let `E`
be the compositum of `F` with the image of `L`, with `L` acting through `τ⁻¹ ∘ i`. Both sides
take the value at the generic point of the Abel map based at the rational point `W`. The first
side carries the base change of the section and its marks along the inclusion of `E`. The second
carries it along `σ⁻¹`, which transports the marks along the isomorphism. Equal values detect
equal residue graphs on `E` (`exists_abel_embedding`). The comparison of constants
(`prodMap_preimage_eq_of_agree`) extends this to the geometric function field.

The marks for every comparison of algebraic closures and the local values of marks are
hypotheses here; `Main` derives them from `HasMarkedPlaces` and Galois descent. -/
theorem MarkCondition.hasTestOver_graph_of_baseChange (ci : ClassicalInputs)
    (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (f : GK K F → Pi1 K F)
    (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure)
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (hmk : ∀ (φ' : AlgebraicClosure K ≃ₐ[K] Kbar K F) (w : HeightOneSpectrum (𝓞 K)),
      Nonempty (MarkedPlace φ' f (SAV.Place.finite w)))
    [IsGalois ℚ L]
    (hval : ∀ (A : SAV.AbVar L) (B : MarkedMap A) (w : HeightOneSpectrum (𝓞 L))
      (Z : MarkedPlace B.φ B.f (SAV.Place.finite w)),
      ∃ x, PointKummer.reduce A Z.r B.generic = A.toGeom (SAV.Place.finite w).Completion x)
    (jK : K →+* L) (i : L →+* Kbar K F) (hi : ∀ a : K, i (jK a) = algebraMap K (Kbar K F) a)
    (τ : RingAut (Kbar K F)) (σ : RingAut (Ω F))
    (hσ : ∀ x, x ∈ geomField K F ↔ σ x ∈ geomField K F)
    (hL : let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
      ∀ x : Ω F, x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange ↔
        σ x ∈ M ⊔ (algebraMap F (Ω F)).fieldRange)
    (W : ValuationSubring (Ω F)) (hW : PointDefinedOver W i) :
    (MarkCondition.graph τ σ).HasTestOver φ f i := by
  let M := ((Kbar K F).val.toRingHom.comp i).fieldRange
  let N := M ⊔ (algebraMap F (Ω F)).fieldRange
  have hNσ (y : Ω F) : σ y ∈ N ↔ y ∈ N := (hL y).symm
  let ρ : RingAut (Kbar K F) := restrictKbar σ
  -- The two embeddings of `L` related by the graph.
  let i₁ : L →+* Kbar K F := τ.symm.toRingHom.comp i
  let i₂ : L →+* Kbar K F := (ρ.trans τ).symm.toRingHom.comp i
  have hM₁ : ((Kbar K F).val.toRingHom.comp i₁).fieldRange = M :=
    markedBase_range_eq_of_twist i τ
  have hM₂ : ((Kbar K F).val.toRingHom.comp i₂).fieldRange = M :=
    markedBase_range_eq_of_twist i (ρ.trans τ)
  have hmem (t : L) : ((i₁ t : Kbar K F) : Ω F) ∈ N :=
    (le_sup_left : M ≤ N) (hM₁ ▸ ⟨t, rfl⟩)
  let _ : Algebra L N := (((Kbar K F).val.toRingHom.comp i₁).codRestrict N hmem).toAlgebra
  let κ₂ : N →+* Ω F := σ.symm.toRingHom.comp N.subtype
  have hκ₁ (t : L) : N.subtype (algebraMap L N t) = (i₁ t : Ω F) := rfl
  have hκ₂ (t : L) : κ₂ (algebraMap L N t) = (i₂ t : Ω F) := rfl
  have hE₁ : N.subtype.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₁).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
    rw [Subfield.fieldRange_subtype, hM₁]
  have hE₂ : κ₂.fieldRange =
      ((Kbar K F).val.toRingHom.comp i₂).fieldRange ⊔ (algebraMap F (Ω F)).fieldRange := by
    rw [hM₂]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine (hNσ _).mp ?_
      change σ (σ.symm (x : Ω F)) ∈ N
      rw [RingEquiv.apply_symm_apply]
      exact x.property
    · intro hy
      exact ⟨⟨σ y, (hNσ y).mpr hy⟩, σ.symm_apply_apply y⟩
  obtain ⟨u₁, hu₁⟩ := exists_markedBase_conjugate_constants jK i hi τ
  obtain ⟨u₂, hu₂⟩ := exists_markedBase_conjugate_constants jK i hi (ρ.trans τ)
  obtain ⟨φB, fB, hcB, hrB, haB, hB⟩ := exists_baseChange_marks ci hF hg f hcont hres hab φ hmk
    i₁ (fun a ↦ ⟨u₁ a, hu₁ a⟩) N N.subtype hκ₁ hE₁
  obtain ⟨φC, fC, hcC, hrC, haC, hC⟩ := exists_baseChange_marks ci hF hg f hcont hres hab φ hmk
    i₂ (fun a ↦ ⟨u₂ a, hu₂ a⟩) N κ₂ hκ₂ hE₂
  obtain ⟨A, a, habel⟩ := exists_abel_embedding ci hF hg i₁ N N.subtype hκ₁ hE₁ W
    (pointDefinedOver_twist i τ W hW)
  let B : MarkedMap A :=
    { F := N, φ := φB, f := fB, cont := hcB, res := hrB, ab := haB, a := a }
  let C : MarkedMap A :=
    { F := N, φ := φC, f := fC, cont := hcC, res := hrC, ab := haC, a := a }
  refine ⟨A, B, C, ?_⟩
  rintro p hp w hw e ⟨β, hβ, he⟩ P ⟨G, hG, H, hH, hGe, hHe, hP⟩
  -- The constants of the two sides.
  let e₁ : Kbar K F →+* Qpbar p := e.comp τ.toRingHom
  let e₂ : Kbar K F →+* Qpbar p := e₁.comp ρ.toRingHom
  have hc₁ (t : L) : e₁ (i₁ t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t)) := by
    change e (τ (τ.symm (i t))) = _
    rw [RingEquiv.apply_symm_apply]
    exact he t
  have hc₂ (t : L) : e₂ (i₂ t) = β (algebraMap (SAV.Place.finite w).Completion _
      (algebraMap L (SAV.Place.finite w).Completion t)) := by
    change e (τ (ρ ((ρ.trans τ).symm (i t)))) = _
    rw [RingEquiv.symm_trans_apply, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    exact he t
  obtain ⟨ZB, hZB, hgB⟩ := hB p hp w hw e₁ β hβ hc₁ G hG hGe
  obtain ⟨ZC, hZC, hgC⟩ := hC p hp w hw e₂ β hβ hc₂ H hH hHe
  obtain ⟨x, hx⟩ := hval A B w ZB
  obtain ⟨y, hy⟩ := hval A C w ZC
  refine ⟨x, y, ⟨ZB, hx⟩, ⟨ZC, hy⟩, ?_⟩
  have hinj : Function.Injective (A.toGeom (SAV.Place.finite w).Completion) :=
    A.map_injective _
  rw [hP, ← hinj.eq_iff, ← hx, ← hy]
  refine (habel ZB.W ZC.W _ ZB.r ZC.r hZB hZC).trans ?_
  constructor
  · intro hagree
    refine prodMap_preimage_eq_of_agree hG hH σ hσ e₁ hGe hHe fun u z ↦ ?_
    have hu : algebraMap F (Ω F) u ∈ N := (le_sup_right : _ ≤ N) ⟨u, rfl⟩
    let t : N := ⟨σ (algebraMap F (Ω F) u), (hNσ _).mpr hu⟩
    have h₂ := hgC t z
    rw [show κ₂ t = algebraMap F (Ω F) u from σ.symm_apply_apply _] at h₂
    refine (hgB t z).trans (Iff.trans ?_ h₂.symm)
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨h', e'⟩ := (hagree t _).mp ⟨h, rfl⟩
      exact ⟨h', congrArg β e'⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨h', e'⟩ := (hagree t _).mpr ⟨h, rfl⟩
      exact ⟨h', congrArg β e'⟩
  · intro heq t z
    have h₃ : (N.subtype t, β z) ∈ G ↔ (κ₂ t, β z) ∈ H := by
      rw [← heq]
      change _ ↔ (σ (σ.symm (t : Ω F)), β z) ∈ G
      rw [RingEquiv.apply_symm_apply]
      rfl
    constructor
    · rintro ⟨h, rfl⟩
      obtain ⟨h', e'⟩ := (hgC t _).mp (h₃.mp ((hgB t _).mpr ⟨h, rfl⟩))
      exact ⟨h', β.injective e'⟩
    · rintro ⟨h, rfl⟩
      obtain ⟨h', e'⟩ := (hgB t _).mp (h₃.mpr ((hgC t _).mpr ⟨h, rfl⟩))
      exact ⟨h', β.injective e'⟩

end SectionConjecture.PartI
