import SectionConjecture.AbelianVarieties.Product
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.LogBound.Projection.Recovery
import SectionConjecture.Standard.Endomorphisms
import SectionConjecture.Standard.IsogenyInverse
import SectionConjecture.Standard.PoincareReducibility
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Semisimplicity of the rational endomorphism algebra

Poincaré's complete reducibility theorem, in the form that `End⁰(G) = ℚ ⊗ End(G)` is a
semisimple `ℚ`-algebra. The algebra is finite-dimensional (`finite_endomorphisms`), so it is
semisimple once its Jacobson radical vanishes, and that holds because every endomorphism `f`
has a `g` with `f g f = N f` for some positive integer `N` (`exists_regular`). For `g` take a
section, up to an integer, of the projection of `G` onto the image of `f`, composed with a
retraction, up to an integer, onto that image. Both come from Poincaré complements
(`exists_poincare_complement`) and inverses of isogenies (`exists_isogeny_inverse`): of the
identity component of `Ker f` for the section, and of the image for the retraction.
-/

open SAV
open scoped TensorProduct

namespace SectionConjecture.Standard

open AV

noncomputable section

/-- An Artinian ring in which every element `x` has some `y` with `x y x = x` (a von Neumann
regular ring) is semisimple: for `x` in the Jacobson radical, `1 - y x` is a unit and kills
`x` on the left. -/
theorem isSemisimpleRing_of_regular {E : Type*} [Ring E] [IsArtinianRing E]
    (h : ∀ x : E, ∃ y, x * y * x = x) : IsSemisimpleRing E := by
  refine IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (eq_bot_iff.mpr fun x hx => ?_)
  rw [← Ideal.jacobson_bot] at hx
  obtain ⟨y, hy⟩ := h x
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hx (-y)
  obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.mp hx (z * y)
  rw [Ideal.mem_bot] at hz hw
  have hz' : z * (1 - y * x) = 1 := by
    rw [← sub_eq_zero, ← hz]
    noncomm_ring
  have hzz : z * y * x + 1 = z := by
    calc z * y * x + 1 = z * y * x + z * (1 - y * x) := by rw [hz']
      _ = z := by noncomm_ring
  have hw' : w * z = 1 := by
    rw [← hzz, ← sub_eq_zero, ← hw]
    noncomm_ring
  have hwu : w = 1 - y * x := by
    calc w = w * (z * (1 - y * x)) := by rw [hz', mul_one]
      _ = 1 - y * x := by rw [← mul_assoc, hw', one_mul]
  have hu : (1 - y * x) * z = 1 := by rw [← hwu, hw']
  have hx0 : x * (1 - y * x) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hy, sub_self]
  refine (Submodule.mem_bot _).mpr ?_
  calc x = x * ((1 - y * x) * z) := by rw [hu, mul_one]
    _ = 0 := by rw [← mul_assoc, hx0, zero_mul]

variable {k : Type} [Field k] [IsAlgClosed k]

/-- The kernel of a represented endomorphism contains an abelian subvariety of finite index:
the identity component of the closed subgroup `Ker f`. -/
theorem exists_kernel_component {G : AbVar k} {f : G.Point k →+ G.Point k}
    (hf : Represented f) :
    ∃ K : Subvariety G, (∀ y ∈ K.points, f y = 0) ∧
      ∃ m : ℕ, 0 < m ∧ ∀ y, f y = 0 → m • y ∈ K.points := by
  obtain ⟨u, hu⟩ := hf
  let W := u.left ⁻¹' {image (0 : G.Point k)}
  have hW : IsClosed W := (isClosed_image 0).preimage u.left.continuous
  have hm (y : G.Point k) : image y ∈ W ↔ f y = 0 := by
    have hr : image (f y) = u.left (image y) := by
      unfold image
      rw [hu]
      rfl
    change u.left (image y) = image 0 ↔ _
    rw [← hr]
    exact image_injective.eq_iff
  have h₀ : image (0 : G.Point k) ∈ W := (hm 0).mpr (map_zero f)
  have hsub (a b : G.Point k) (ha : image a ∈ W) (hb : image b ∈ W) : image (a - b) ∈ W := by
    rw [hm] at ha hb ⊢
    rw [map_sub, ha, hb, sub_zero]
  refine ⟨identityComponent W hW h₀ hsub, fun y hy => (hm y).mp
    (connectedComponentIn_subset _ _ hy), ?_⟩
  obtain ⟨m, hm0, hmK⟩ := exists_nsmul_mem_identityComponent hW h₀ hsub
  exact ⟨m, hm0, fun y hy => hmK y ((hm y).mpr hy)⟩

omit [IsAlgClosed k] in
/-- A finite subgroup is killed by its order. -/
private theorem nsmul_card_eq_zero {G : AbVar k} {B C : Subvariety G}
    (hfin : ((B.points ⊓ C.points : AddSubgroup (G.Point k)) : Set (G.Point k)).Finite)
    {x : G.Point k} (hxB : x ∈ B.points) (hxC : x ∈ C.points) :
    Nat.card (B.points ⊓ C.points : AddSubgroup (G.Point k)) • x = 0 := by
  have : Finite (B.points ⊓ C.points : AddSubgroup (G.Point k)) := hfin.to_subtype
  exact congrArg Subtype.val (card_nsmul_eq_zero'
    (G := (B.points ⊓ C.points : AddSubgroup (G.Point k))) (x := ⟨x, hxB, hxC⟩))

omit [IsAlgClosed k] in
private theorem card_pos {G : AbVar k} {B C : Subvariety G}
    (hfin : ((B.points ⊓ C.points : AddSubgroup (G.Point k)) : Set (G.Point k)).Finite) :
    0 < Nat.card (B.points ⊓ C.points : AddSubgroup (G.Point k)) := by
  have : Finite (B.points ⊓ C.points : AddSubgroup (G.Point k)) := hfin.to_subtype
  exact Nat.card_pos

variable [CharZero k]

/-- A retraction, up to an integer, onto an abelian subvariety: project along a Poincaré
complement. -/
theorem exists_retraction {G : AbVar k} (B : Subvariety G) :
    ∃ (ρ : G.Point k →+ B.variety.Point k) (n : ℕ), 0 < n ∧ Represented ρ ∧
      ∀ z, ρ (B.embed z) = n • z := by
  obtain ⟨C, hsum, hfin⟩ := exists_poincare_complement B
  set X := B.variety.prod C.variety
  let e := prodEquiv B.variety C.variety k
  let p₁ : X.Point k →+ B.variety.Point k := (AddMonoidHom.fst _ _).comp e.toAddMonoidHom
  let p₂ : X.Point k →+ C.variety.Point k := (AddMonoidHom.snd _ _).comp e.toAddMonoidHom
  have hp₁ : Represented p₁ := ⟨CategoryTheory.CartesianMonoidalCategory.fst _ _, fun _ => rfl⟩
  have hp₂ : Represented p₂ := ⟨CategoryTheory.CartesianMonoidalCategory.snd _ _, fun _ => rfl⟩
  have hB : Represented (B.embed (K := k)) := ⟨B.varietyInclusion, fun _ => rfl⟩
  have hC : Represented (C.embed (K := k)) := ⟨C.varietyInclusion, fun _ => rfl⟩
  let σ : X.Point k →+ G.Point k := B.embed.comp p₁ + C.embed.comp p₂
  have hσ : Represented σ := (hB.comp hp₁).add (hC.comp hp₂)
  have hσpt (b : B.variety.Point k) (c : C.variety.Point k) :
      σ (prodPoint b c) = B.embed b + C.embed c := by
    change B.embed (e (prodPoint b c)).1 + C.embed (e (prodPoint b c)).2 = _
    rw [prodEquiv_prodPoint]
  have hsurj : Function.Surjective σ := by
    intro x
    obtain ⟨b, hb, c, hc, rfl⟩ := hsum x
    obtain ⟨b', rfl⟩ := (B.range_embed b).mpr hb
    obtain ⟨c', rfl⟩ := (C.range_embed c).mpr hc
    exact ⟨prodPoint b' c', hσpt b' c'⟩
  have hker (z : X.Point k) (hz : σ z = 0) : Nat.card (B.points ⊓ C.points : AddSubgroup _) • z
      = 0 := by
    rw [← e.symm_apply_apply z] at hz ⊢
    generalize e z = w at hz ⊢
    obtain ⟨b, c⟩ := w
    rw [prodEquiv_symm, hσpt] at hz
    rw [prodEquiv_symm, ← prodPoint_smul]
    have hbB : B.embed b ∈ B.points := (B.range_embed _).mp ⟨b, rfl⟩
    have hcC : C.embed c ∈ C.points := (C.range_embed _).mp ⟨c, rfl⟩
    have hbC : B.embed b ∈ C.points := eq_neg_of_add_eq_zero_left hz ▸ C.points.neg_mem hcC
    have hcB : C.embed c ∈ B.points := by
      rw [eq_neg_of_add_eq_zero_right hz]
      exact B.points.neg_mem hbB
    have h₁ := B.embed_injective (K := k) (a₁ := _ • b) (a₂ := 0) (by
      rw [map_nsmul, map_zero, nsmul_card_eq_zero hfin hbB hbC])
    have h₂ := C.embed_injective (K := k) (a₁ := _ • c) (a₂ := 0) (by
      rw [map_nsmul, map_zero]
      exact nsmul_card_eq_zero hfin hcB hcC)
    rw [h₁, h₂, prodPoint_zero]
  obtain ⟨ψ, hψ, hψσ⟩ := exists_isogeny_inverse hσ hsurj (card_pos hfin) hker
  refine ⟨p₁.comp ψ, _, card_pos hfin, hp₁.comp hψ, fun z => ?_⟩
  have h : B.embed z = σ (prodPoint z 0) := by rw [hσpt, map_zero, add_zero]
  change (e (ψ (B.embed z))).1 = _
  rw [h, hψσ, ← prodPoint_smul, smul_zero, prodEquiv_prodPoint]

/-- A section, up to an integer, of the projection of `G` onto the image of a represented
endomorphism: invert the isogeny from a Poincaré complement of the identity component of the
kernel onto the image. -/
theorem exists_image_section {G : AbVar k} {f : G.Point k →+ G.Point k} (hf : Represented f) :
    ∃ (H : Subvariety G) (q : G.Point k →+ H.variety.Point k)
      (s : H.variety.Point k →+ G.Point k) (n : ℕ), 0 < n ∧ Represented q ∧ Represented s ∧
      (∀ x, H.embed (q x) = f x) ∧ ∀ x, q (s (q x)) = n • q x := by
  obtain ⟨K, hK, m, hm, hmK⟩ := exists_kernel_component hf
  obtain ⟨C, hsum, hfin⟩ := exists_poincare_complement K
  obtain ⟨u, hu⟩ := hf
  obtain ⟨H, hH⟩ := image_subgroup u hu
  obtain ⟨q, hq, hqs, hqf⟩ := lift_to_image hu H hH
  have hC : Represented (C.embed (K := k)) := ⟨C.varietyInclusion, fun _ => rfl⟩
  have hqK (y : G.Point k) (hy : y ∈ K.points) : q y = 0 :=
    H.embed_injective (by rw [hqf, hK y hy, map_zero])
  have hsurj : Function.Surjective (q.comp C.embed) := by
    intro z
    obtain ⟨x, rfl⟩ := hqs z
    obtain ⟨κ, hκ, c, hc, rfl⟩ := hsum x
    obtain ⟨y, rfl⟩ := (C.range_embed c).mpr hc
    refine ⟨y, ?_⟩
    change q (C.embed y) = q (κ + C.embed y)
    rw [map_add, hqK κ hκ, zero_add]
  set e := Nat.card (K.points ⊓ C.points : AddSubgroup (G.Point k))
  have hker (y : C.variety.Point k) (hy : q.comp C.embed y = 0) : (e * m) • y = 0 := by
    have hfy : f (C.embed y) = 0 := by
      rw [← hqf]
      exact (congrArg H.embed hy).trans (map_zero _)
    have hC' : m • C.embed y ∈ C.points :=
      C.points.nsmul_mem ((C.range_embed _).mp ⟨y, rfl⟩) m
    apply C.embed_injective (K := k)
    rw [map_nsmul, map_zero, mul_smul]
    exact nsmul_card_eq_zero hfin (hmK _ hfy) hC'
  obtain ⟨h, hh, hhq⟩ :=
    exists_isogeny_inverse (hq.comp hC) hsurj (Nat.mul_pos (card_pos hfin) hm) hker
  refine ⟨H, q, C.embed.comp h, e * m, Nat.mul_pos (card_pos hfin) hm, hq, hC.comp hh, hqf,
    fun x => ?_⟩
  obtain ⟨y, hy⟩ := hsurj (q x)
  rw [← hy]
  change q (C.embed (h (q.comp C.embed y))) = (e * m) • q.comp C.embed y
  rw [hhq, map_nsmul, map_nsmul]
  rfl

/-- Every represented endomorphism `f` has a represented `g` with `f g f = N f` for some
positive integer `N`, so `End⁰(G)` is von Neumann regular. -/
theorem exists_regular {G : AbVar k} {f : G.Point k →+ G.Point k} (hf : Represented f) :
    ∃ g : G.Point k →+ G.Point k, Represented g ∧
      ∃ N : ℕ, 0 < N ∧ ∀ x, f (g (f x)) = N • f x := by
  obtain ⟨H, q, s, n, hn, -, hs, hqf, hsq⟩ := exists_image_section hf
  obtain ⟨ρ, n', hn', hρ, hρe⟩ := exists_retraction H
  refine ⟨s.comp ρ, hs.comp hρ, n' * n, Nat.mul_pos hn' hn, fun x => ?_⟩
  change f (s (ρ (f x))) = _
  rw [← hqf x, hρe, map_nsmul, map_nsmul, ← hqf, hsq, map_nsmul, mul_smul]

end

/-- **Standard result.** For an abelian variety `G` over an algebraically closed field `k` of
characteristic zero, `End⁰(G) = ℚ ⊗ End(G)` is a semisimple `ℚ`-algebra. Mumford, *Abelian
Varieties*, §19, from Theorem 1 (Poincaré complete reducibility): `G` is isogenous to
`∏ Gᵢ^{nᵢ}` with `Gᵢ` simple and pairwise non-isogenous, so `End⁰(G) ≅ ∏ M_{nᵢ}(End⁰(Gᵢ))`
with each `End⁰(Gᵢ)` a division algebra. Here `End(G)` is `LogBound.Projection.ring G k`, the
represented endomorphisms of the geometric points: since `k` is algebraically closed and `G` is
reduced, a morphism `G → G` is determined by its action on `G(k)`.

Proved here from `End(G)` being finitely generated (`finite_endomorphisms`) and from
`exists_regular`, which uses Poincaré complements and inverses of isogenies. -/
theorem isSemisimpleRing_rationalEnd {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (G : AbVar k) : IsSemisimpleRing (ℚ ⊗[ℤ] LogBound.Projection.ring G k) := by
  let R := LogBound.Projection.ring G k
  have : Module.Finite ℤ R := finite_endomorphisms G k
  have : IsArtinianRing (ℚ ⊗[ℤ] R) := IsArtinianRing.of_finite ℚ _
  let ι : R →ₗ[ℤ] ℚ ⊗[ℤ] R := TensorProduct.mk ℤ ℚ R 1
  have hloc : IsLocalizedModule (nonZeroDivisors ℤ) ι :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors ℤ) ℚ ι).mpr
      (TensorProduct.isBaseChange ℤ R ℚ)
  have hι (r s : R) : ι (r * s) = ι r * ι s := by
    change (1 : ℚ) ⊗ₜ (r * s) = (1 ⊗ₜ r) * (1 ⊗ₜ s)
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  apply isSemisimpleRing_of_regular
  intro x
  obtain ⟨⟨r, ⟨c, hc⟩⟩, hx⟩ := hloc.surj x
  replace hx : c • x = ι r := hx
  have hc0 : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hc)
  obtain ⟨g, hg, N, hN, hgN⟩ := exists_regular r.2
  let g' : R := ⟨g, hg⟩
  have hrgr : r * g' * r = N • r := Subtype.ext (AddMonoidHom.ext fun y => hgN y)
  have hx' : x = (c : ℚ)⁻¹ • ι r := by
    rw [← hx, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨((c : ℚ) / N) • ι g', ?_⟩
  rw [hx']
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← hι, ← hι, hrgr, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

end SectionConjecture.Standard
