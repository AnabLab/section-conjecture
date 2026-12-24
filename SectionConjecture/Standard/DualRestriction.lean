import Mathlib.AlgebraicGeometry.Group.Smooth
import Mathlib.Data.Fintype.Pigeonhole
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Represented
import SectionConjecture.AbelianVarieties.Subvariety.Component
import SectionConjecture.Standard.TorsionFinite
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.FieldMultiplicationFlat
import OAI.ArithmeticGeometry.OrdinaryLocus.Openness.ProperPointLifting
import SectionConjecture.AbelianVarieties.Subvariety.Group
import SectionConjecture.LogBound.Extension.Hom
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.DualProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Rigid
import OAI.AlgebraicGeometry.FunctionFieldBSD.EtaleCohomology.DescProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.HopProof
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Rep
import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Tangent
import OAI.AlgebraicGeometry.FunctionFieldBSD.Resolution.Instance
import OAI.AlgebraicGeometry.FunctionFieldBSD.WeilRestriction.Representation

/-!
# A homomorphism that restricts to an isogeny on an abelian subvariety

For an abelian subvariety `i : B ↪ G` and an ample sheaf `L` on `G`, the composite
`i^∨ ∘ φ_L : G → B^∨` restricts on `B` to `φ_{L|B}`, an isogeny. This is the input from the
theory of the dual abelian variety in the proof of Poincaré complete reducibility
(`Standard.exists_poincare_complement`). The two elementary inputs of that proof are here too:
multiplication by `n > 0` is surjective on rational points in every characteristic, and a fixed
multiple of every point of a closed subgroup lies in its identity component.
-/

open CategoryTheory MonoidalCategory AlgebraicGeometry SAV TopologicalSpace
open scoped MonObj

namespace SectionConjecture.Standard

open AV

noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k]

open OAI.ArithmeticGeometry.OrdinaryLocus.Openness in
/-- Multiplication by `n > 0` is surjective on the rational points of an abelian variety over
an algebraically closed field, in every characteristic: it is finite (`isFinite_times`), hence
surjective (openai/math's `surjective_flat_multiplication_of_isFinite`), and a proper surjection
lifts rational points. -/
theorem nsmul_surjective (A : AbVar k) {n : ℕ} (hn : 0 < n) :
    Function.Surjective (fun x : A.Point k => n • x) := by
  have : Smooth A.sch.hom := smooth_of_grpObj A.sch.hom
  have : IsFinite ((𝟙 A.sch) ^ n).left := isFinite_times A hn
  have hs := (FieldMultiplicationFlat.Construction.surjective_flat_multiplication_of_isFinite
    A.sch n).1
  have : Surjective ((𝟙 A.sch) ^ n).left := hs
  let e : 𝟙_ (Over (Spec (.of k))) ≅ spec k k :=
    Over.isoMk (Iso.refl _) (by
      change 𝟙 _ ≫ (spec k k).hom = 𝟙 _
      rw [spec_self, Category.id_comp])
  intro x
  obtain ⟨a, ha⟩ := ProperPointLifting.Construction.exists_point_lift_of_proper_surjective
    ((𝟙 A.sch) ^ n) (e.hom ≫ Additive.toMul x)
  refine ⟨Additive.ofMul (e.inv ≫ a), ?_⟩
  change Additive.ofMul ((e.inv ≫ a) ^ n) = x
  rw [← Category.comp_id (e.inv ≫ a), ← MonObj.comp_pow, Category.assoc, ha,
    Iso.inv_hom_id_assoc]
  rfl

/-- Some multiple `n • z` of every point `z` of a closed subgroup lies in its identity
component: the subgroup has finitely many irreducible components, and two multiples in one
component differ by a point of the identity component. -/
private theorem exists_nsmul_mem_identityComponent {G : AbVar k} {W : Set G.sch.left}
    (hW : IsClosed W) (h₀ : image (0 : G.Point k) ∈ W)
    (hsub : ∀ a b : G.Point k, image a ∈ W → image b ∈ W → image (a - b) ∈ W) :
    ∃ n : ℕ, 0 < n ∧ ∀ z : G.Point k, image z ∈ W →
      n • z ∈ (identityComponent W hW h₀ hsub).points := by
  classical
  let B := identityComponent W hW h₀ hsub
  let D : AddSubgroup (G.Point k) :=
    AddSubgroup.ofSub {z | image z ∈ W} ⟨0, h₀⟩ (fun a ha b hb ↦ by
      change image (a + -b) ∈ W
      rw [← sub_eq_add_neg]
      exact hsub a b ha hb)
  have : CompactSpace G.sch.left := QuasiCompact.compactSpace_of_compactSpace G.sch.hom
  have : IsNoetherian G.sch.left := { __ := LocallyOfFiniteType.isLocallyNoetherian G.sch.hom }
  obtain ⟨S, hSf, _, hSi, hSU⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hW
  let : Fintype S := hSf.fintype
  let n := Fintype.card S
  have hdiff {Z : Set G.sch.left} (hZ : Z ∈ S) {a b : G.Point k}
      (ha : image a ∈ Z) (hb : image b ∈ Z) : b - a ∈ B.points := by
    have hZW : Z ⊆ W := hSU ▸ Set.subset_sUnion_of_mem hZ
    have hshift : Set.MapsTo (shift a).left W W :=
      closed_subset_of_points hW (hW.preimage (shift a).left.continuous) (fun u hu ↦ by
        change (shift a).left (image u) ∈ W
        rw [shift_image]
        exact hsub u a hu (hZW ha))
    have hz : image (0 : G.Point k) ∈ (shift a).left '' Z :=
      ⟨_, ha, by rw [shift_image, sub_self]⟩
    change image (b - a) ∈ connectedComponentIn W (image (0 : G.Point k))
    have hc := (hSi Z hZ).2.isPreconnected.image _ (shift a).left.continuous.continuousOn
    exact hc.subset_connectedComponentIn hz (hshift.mono_left hZW).image_subset
      ⟨_, hb, shift_image a b⟩
  refine ⟨n.factorial, Nat.factorial_pos n, fun z hz ↦ ?_⟩
  have hm (i : Fin (n + 1)) : ∃ Z : S, image (i.val • z) ∈ Z.val := by
    have hi : image (i.val • z) ∈ W := D.nsmul_mem (show z ∈ D from hz) i.val
    rw [hSU] at hi
    obtain ⟨Z, hZ, hi⟩ := Set.mem_sUnion.mp hi
    exact ⟨⟨Z, hZ⟩, hi⟩
  choose Z hZ using hm
  obtain ⟨i, j, hij, he⟩ : ∃ i j : Fin (n + 1), i < j ∧ Z i = Z j := by
    obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt Z (by simp [n])
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i, j, h, he⟩
    · exact ⟨j, i, h, he.symm⟩
  have hd : (j.val - i.val) • z ∈ B.points := by
    rw [sub_nsmul _ (Fin.le_iff_val_le_val.mp hij.le)]
    exact hdiff (Z i).property (hZ i) (he.symm ▸ hZ j)
  obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hij)
    ((Nat.sub_le ..).trans (Nat.le_of_lt_succ j.isLt))
  rw [ht, mul_comm, mul_smul]
  exact B.points.nsmul_mem hd t

/-- The identity component of the kernel of a represented homomorphism `ψ : G → H`: an abelian
subvariety `C` with `C ⊆ Ker ψ` and `n • Ker ψ ⊆ C` for some `n > 0`. -/
theorem exists_kernel_identityComponent {G H : AbVar k} {ψ : G.Point k →+ H.Point k}
    (hψ : Represented ψ) :
    ∃ C : Subvariety G, (∀ c ∈ C.points, ψ c = 0) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ z, ψ z = 0 → n • z ∈ C.points := by
  obtain ⟨g, hg⟩ := hψ
  let W := g.left ⁻¹' {image (0 : H.Point k)}
  have hW : IsClosed W := (isClosed_image 0).preimage g.left.continuous
  have hm (y : G.Point k) : image y ∈ W ↔ ψ y = 0 := by
    change g.left (image y) = image 0 ↔ _
    rw [show g.left (image y) = image (ψ y) by
      unfold image
      rw [hg]
      rfl]
    exact image_injective.eq_iff
  have h₀ : image (0 : G.Point k) ∈ W := (hm 0).mpr (map_zero ψ)
  have hsub (a b : G.Point k) (ha : image a ∈ W) (hb : image b ∈ W) :
      image (a - b) ∈ W := (hm (a - b)).mpr (by
        rw [map_sub, (hm a).mp ha, (hm b).mp hb, sub_zero])
  obtain ⟨n, hn, hnC⟩ := exists_nsmul_mem_identityComponent hW h₀ hsub
  exact ⟨identityComponent W hW h₀ hsub,
    fun c hc ↦ (hm c).mp (connectedComponentIn_subset _ _ hc),
    n, hn, fun z hz ↦ hnC z ((hm z).mpr hz)⟩

open OAI.NumberTheory.Transcendence LogBound.Vertical in
/-- **Standard result.** For an abelian subvariety `i : B ↪ G` of an abelian variety over an
algebraically closed field, there is a homomorphism `ψ : G → H` of abelian varieties whose
restriction to `B` is an isogeny `B → H`. Take an ample sheaf `L` on `G` (`G` is projective,
J. S. Milne, *Abelian Varieties* (v2.00, 2008), Theorem 6.4), `H = B^∨` and
`ψ = i^∨ ∘ φ_L : G → G^∨ → B^∨`. Its restriction to `B` is `φ_{L|B}` (Milne, proof of
Proposition 10.1, p. 42), and `L|B` is ample (Milne, Proposition 6.6(b)), so `φ_{L|B}` has
finite kernel `K(L|B)` (Milne, Proposition 8.1) and maps `B` onto `Pic⁰(B) = B^∨(k)` (Milne,
Proposition 8.14; D. Mumford, *Abelian Varieties*, §8, Theorem 1 and §6, Application 1).

Stated on rational points: `ψ` is represented by a morphism, every point of `H` is the image
of a point of `B`, and only finitely many points of `B` map to `0`.

Proof: from openai/math's `DualTheory.split` (`split_core`) applied to `B ↪ G`. It gives
`r : G → B` with `r ∘ i = n_B` for some `n ≠ 0`; take `H = B` and `ψ = r`. -/
theorem exists_hom_restrict_isogeny {G : AbVar k} (B : Subvariety G) :
    ∃ (H : AbVar k) (ψ : G.Point k →+ H.Point k), Represented ψ ∧
      (∀ y : H.Point k, ∃ b ∈ B.points, ψ b = y) ∧
      {b : G.Point k | b ∈ B.points ∧ ψ b = 0}.Finite := by
  obtain ⟨i, hi⟩ := model_hom B.varietyInclusion
  have hic : IsClosedImmersion i.alg.hom := by
    rw [← AGp.asOver_left, hi]
    exact B.inclusion_closed
  obtain ⟨n, r, hn, hr⟩ := AGp.DualTheory.split (model_abVar B.variety) (model_abVar G) i hic
  let ψ : G.Point k →+ B.variety.Point k :=
    ((points B.variety k).symm.toAddMonoidHom.comp (r.pt (base k k))).comp
      (points G k).toAddMonoidHom
  have hψ (y : G.Point k) : points B.variety k (ψ y) = r.pt (base k k) (points G k y) := by
    simp [ψ]
  have hemb (z : B.variety.Point k) :
      points G k (B.embed z) = i.pt (base k k) (points B.variety k z) := by
    change (model G).evalOver (base k k) (Additive.toMul z ≫ B.varietyInclusion) = _
    rw [← hi]
    exact AGp.evalOver_asOver i (Additive.toMul z)
  have hψe (z : B.variety.Point k) : ψ (B.embed z) = n • z := by
    apply (points B.variety k).injective
    rw [hψ, hemb, map_nsmul]
    simpa using AGp.congr_pt hr (points B.variety k z)
  refine ⟨B.variety, ψ, ⟨r.asOver, fun y => ?_⟩, fun y => ?_, ?_⟩
  · apply ((model B.variety).evalOver (base k k)).injective
    change points B.variety k (ψ y) = _
    rw [hψ]
    exact (AGp.evalOver_asOver r (Additive.toMul y)).symm
  · obtain ⟨z, rfl⟩ := nsmul_surjective B.variety (Nat.pos_of_ne_zero hn) y
    exact ⟨B.embed z, (B.range_embed _).mp ⟨z, rfl⟩, hψe z⟩
  · have hfin : {z : B.variety.Point k | n • z = 0}.Finite :=
      Set.finite_coe_iff.mp (finite_nsmul_eq_zero B.variety k (Nat.pos_of_ne_zero hn))
    refine (hfin.image B.embed).subset ?_
    rintro b ⟨hb, h0⟩
    obtain ⟨z, rfl⟩ := (B.range_embed b).mpr hb
    exact ⟨z, (hψe z).symm.trans h0, rfl⟩

end

end SectionConjecture.Standard
