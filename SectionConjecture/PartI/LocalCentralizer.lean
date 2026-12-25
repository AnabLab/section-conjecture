import Mathlib.GroupTheory.Abelianization.Finite
import Mathlib.Topology.Algebra.ClopenNhdofOne
import SectionConjecture.PartI.LocalTateFixed
import SectionConjecture.Standard.GeometricAbelianization

/-!
# Abelian sections have no local geometric centralizer

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.141–144): the geometric centralizer of an abelian
section "is zero over a number field or a finite extension of a local field, by finiteness of
rational torsion". This file proves the local case, `local_mem_closure_commutator`.

Let `Δ` be the geometric fundamental group and `Δ'` the closure of its commutator subgroup. If a
geometric element `a` commutes modulo `Δ'` with values of a section, its image in each Tate module
of the Jacobian is fixed by the corresponding Galois elements
(`Standard.exists_geometricAbelianization_tateModule`). If only zero is fixed, `a` lies in every
`abelianLevel K F p n`, hence in `Δ'` (`mem_closure_commutator_of_abelianLevel`).

The argument is that of #1678 for an open subgroup of the global Galois group. We state it for any
family of Galois elements without nonzero fixed vectors
(`mem_closure_commutator_of_tate_fixed`), so that it serves both cases.
-/

namespace SectionConjecture.PartI

open IsDedekindDomain
open scoped _root_.NumberField

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- The closed commutator subgroup of a subgroup `D` of `π₁(X)` is detected by the continuous
finite abelian quotients of `D`. Used for draft Lemma 8.2 (`lem:graph`, cutjoint.tex
l.141–144). -/
theorem mem_closure_commutator_of_finite_abelian [CharZero K] (D : Subgroup (Pi1 K F))
    (x : D) (hx : ∀ (A : Type) [CommGroup A] [Finite A] (φ : D →* A),
      IsOpen (φ.ker : Set D) → φ x = 1) :
    x.val ∈ (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let C := (⁅D, D⁆ : Subgroup (Pi1 K F)).topologicalClosure
  by_contra hn
  let q := QuotientGroup.mk' (inertiaKernel K F)
  have hopen : IsOpen {v : Gal(Ω F / F) | x.val * q v ∉ C} :=
    (Subgroup.isClosed_topologicalClosure _).isOpen_compl.preimage
      (continuous_const.mul QuotientGroup.continuous_mk)
  have hone : (1 : Gal(Ω F / F)) ∈ {v | x.val * q v ∉ C} := by
    change x.val * q 1 ∉ C
    simpa only [map_one, mul_one] using hn
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hopen hone
  let U : OpenNormalSubgroup (Pi1 K F) :=
    { toSubgroup := V.toSubgroup.map q
      isOpen' := QuotientGroup.isOpenMap_coe _ V.toOpenSubgroup.isOpen
      isNormal' := V.isNormal'.map q (QuotientGroup.mk'_surjective _) }
  have hU (z : U) : x.val * z.val ∉ C := by
    obtain ⟨v, hv, he⟩ := z.property
    rw [← he]
    exact hV hv
  let f := (QuotientGroup.mk' U.toSubgroup).comp D.subtype
  let φ : D →* Abelianization f.range := Abelianization.of.comp f.rangeRestrict
  have : Finite (Pi1 K F ⧸ U.toSubgroup) :=
    Subgroup.quotient_finite_of_isOpen _ U.toOpenSubgroup.isOpen
  have hfopen : IsOpen (f.ker : Set D) := by
    have hcoe : Continuous ((↑) : D → Pi1 K F) := continuous_subtype_val
    convert U.toOpenSubgroup.isOpen.preimage hcoe using 1
    ext d
    exact QuotientGroup.eq_one_iff d.val
  have hle : f.ker ≤ φ.ker := by
    intro d hd
    rw [← MonoidHom.ker_rangeRestrict f, MonoidHom.mem_ker] at hd
    change Abelianization.of (f.rangeRestrict d) = 1
    rw [hd, map_one]
  have hx' : f.rangeRestrict x ∈ commutator f.range := by
    rw [← Abelianization.ker_of]
    exact hx _ φ (Subgroup.isOpen_mono hle hfopen)
  have himage : (commutator D).map f.rangeRestrict = commutator f.range := by
    change Subgroup.map f.rangeRestrict ⁅(⊤ : Subgroup D), ⊤⁆ =
      ⁅(⊤ : Subgroup f.range), ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top,
      f.rangeRestrict.range_eq_top_of_surjective f.rangeRestrict_surjective]
  rw [← himage] at hx'
  obtain ⟨y, hy, he⟩ := hx'
  have hy' : y.val ∈ C := by
    apply Subgroup.le_topologicalClosure
    have hm : Subgroup.map D.subtype (commutator D) = ⁅D, D⁆ := by
      change Subgroup.map D.subtype ⁅(⊤ : Subgroup D), ⊤⁆ = _
      rw [Subgroup.map_commutator, Subgroup.map_top, D.range_subtype]
    rw [← hm]
    exact ⟨y, hy, rfl⟩
  have he' : QuotientGroup.mk' U.toSubgroup x.val = QuotientGroup.mk' U.toSubgroup y.val :=
    (congrArg Subtype.val he).symm
  have hz : x.val⁻¹ * y.val ∈ U.toSubgroup := QuotientGroup.eq.mp he'
  apply hU ⟨_, hz⟩
  change x.val * (x.val⁻¹ * y.val) ∈ C
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hy'

/-- The closed commutator subgroup of the geometric fundamental group `Δ` contains the
intersection of the levels `Δ_n = abelianLevel K F p n` over all primes `p` and all `n`. This is
how draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.141–144) passes from the Tate modules of the
Jacobian to `Δ`. A continuous finite abelian quotient of `Δ` of order `N` is detected by its
`p`-parts, the `(N / p^k)`-th powers for `p^k ∥ N`. The `p`-part has exponent dividing `p^k`, so
it kills `Δ_k`. The proof is that of #1678. -/
theorem mem_closure_commutator_of_abelianLevel [CharZero K] {a : Pi1 K F}
    (ha : a ∈ (pi1Res K F).ker) (hlev : ∀ p : ℕ, p.Prime → ∀ n, a ∈ abelianLevel K F p n) :
    a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  refine mem_closure_commutator_of_finite_abelian (pi1Res K F).ker ⟨a, ha⟩ fun A _ _ φ hφ ↦ ?_
  have hN : Nat.card A ≠ 0 := Nat.card_pos.ne'
  have hpart (p : ℕ) (hp : p.Prime) : φ ⟨a, ha⟩ ^ (ordCompl[p] (Nat.card A)) = 1 := by
    let ψ : (pi1Res K F).ker →* A := (powMonoidHom (ordCompl[p] (Nat.card A))).comp φ
    have hψ (y : (pi1Res K F).ker) : ψ y ^ (p ^ (Nat.card A).factorization p) = 1 := by
      change (φ y ^ ordCompl[p] (Nat.card A)) ^ p ^ (Nat.card A).factorization p = 1
      rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self]
      exact pow_card_eq_one'
    let S : Subgroup (Pi1 K F) := ψ.ker.map (pi1Res K F).ker.subtype
    have hS : IsClosed (S : Set (Pi1 K F)) := by
      have hψo : IsOpen (ψ.ker : Set ↥(pi1Res K F).ker) :=
        Subgroup.isOpen_mono (fun y hy ↦ by
          change φ y ^ ordCompl[p] (Nat.card A) = 1
          rw [MonoidHom.mem_ker.mp hy, one_pow]) hφ
      have hψc : IsClosed (ψ.ker : Set ↥(pi1Res K F).ker) := Subgroup.isClosed_of_isOpen _ hψo
      rw [Subgroup.coe_map]
      exact (isClosed_ker_pi1Res K F).isClosedEmbedding_subtypeVal.isClosedMap _ hψc
    have hle : abelianLevel K F p ((Nat.card A).factorization p) ≤ S := by
      refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ ?_) hS
      · have h1 : (pi1Res K F).ker =
            (⊤ : Subgroup ↥(pi1Res K F).ker).map (pi1Res K F).ker.subtype := by
          rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
        rw [h1, ← Subgroup.map_commutator]
        exact Subgroup.map_mono (Abelianization.commutator_subset_ker ψ)
      · refine (Subgroup.closure_le S).mpr fun x hx ↦ ?_
        obtain ⟨_, ⟨y, hy, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
        obtain ⟨c, rfl⟩ := isConj_iff.mp hconj
        refine ⟨⟨c * y * c⁻¹, (pi1Res K F).normal_ker.conj_mem y hy c⟩ ^
          p ^ (Nat.card A).factorization p, ?_, ?_⟩
        · rw [SetLike.mem_coe, MonoidHom.mem_ker, map_pow]
          exact hψ _
        simp only [map_pow, Subgroup.coe_subtype, conj_pow]
    obtain ⟨y, hy, hya⟩ := hle (hlev p hp _)
    rwa [show y = ⟨a, ha⟩ from Subtype.ext hya] at hy
  rw [← orderOf_eq_one_iff]
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  exact Nat.not_dvd_ordCompl hp hN (hpd.trans (orderOf_dvd_of_pow_eq_one (hpart p hp)))

/-- **Abelian sections have no geometric centralizer**, given the vanishing of the fixed vectors
in the Tate modules (draft Lemma 8.2, `lem:graph`, cutjoint.tex l.141–144). Let `f` be a section of
`π₁(X) → G_K`, not necessarily a homomorphism, and `γ` a family in `G_K` that fixes no nonzero
element of `T_p J_X`, for every prime `p`. A geometric element `a` that commutes with every
`f (γ i)` modulo the closed commutator subgroup `Δ'` of the geometric fundamental group lies in
`Δ'`. The proof is that of #1678. -/
theorem mem_closure_commutator_of_tate_fixed [CharZero K] (hF : IsCurveFunctionField K F)
    (f : GK K F → Pi1 K F) (hres : ∀ g, pi1Res K F (f g) = g) {I : Type*} (γ : I → GK K F)
    (hT : ∀ (p : ℕ) [Fact p.Prime] (t : TauCeti.TateModule p (hF.jacobian.Point (Kbar K F))),
      (∀ i, TauCeti.TateModule.map (hF.jacobian.map (γ i).toAlgHom) t = t) → t = 0)
    {a : Pi1 K F} (ha : a ∈ (pi1Res K F).ker)
    (hc : ∀ i, a * f (γ i) * a⁻¹ * (f (γ i))⁻¹ ∈
      (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure) :
    a ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ : Subgroup (Pi1 K F)).topologicalClosure := by
  refine mem_closure_commutator_of_abelianLevel ha fun p hp n ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨φ, -, -, -, hlev, hconj⟩ := Standard.exists_geometricAbelianization_tateModule hF p
  have hkill (δ : (pi1Res K F).ker)
      (hδ : (δ : Pi1 K F) ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ :
        Subgroup (Pi1 K F)).topologicalClosure) : (φ δ).toAdd = 0 :=
    TauCeti.TateModule.ext fun m ↦ by
      rw [(hlev m δ).mpr (closure_commutator_le_abelianLevel p m hδ), map_zero]
  have h0 : (φ ⟨a, ha⟩).toAdd = 0 := by
    refine hT p _ fun i ↦ ?_
    have hfg := hconj (f (γ i)) ⟨a, ha⟩
    rw [hres] at hfg
    rw [← hfg]
    have hmem : ((⟨a, ha⟩ * (MulAut.conjNormal (f (γ i)) ⟨a, ha⟩)⁻¹ : (pi1Res K F).ker) :
        Pi1 K F) ∈ (⁅(pi1Res K F).ker, (pi1Res K F).ker⁆ :
          Subgroup (Pi1 K F)).topologicalClosure := by
      rw [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
      convert hc i using 1
      group
    have h1 := hkill _ hmem
    rw [map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg, sub_eq_zero] at h1
    exact h1.symm
  exact (hlev n ⟨a, ha⟩).mp (by rw [h0, map_zero])

/-- **Abelian sections have no local geometric centralizer** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.141–144: "Their geometric centralizer is zero over … a finite extension of a local
field, by finiteness of rational torsion"). Let `w` be a finite place of `E` and `U` an open
subgroup of `G_{E_w}`. A geometric element `a` that commutes with `fE` modulo `closure ⁅Δ, Δ⁆` on
the image of `U` lies in `closure ⁅Δ, Δ⁆`, since `U` fixes no nonzero element of the Tate modules
of the Jacobian (`local_tate_fixed_zero`). -/
theorem local_mem_closure_commutator {E FE : Type} [Field E] [NumberField E] [Field FE]
    [Algebra E FE] (hFE : IsCurveFunctionField E FE) (fE : GK E FE → Pi1 E FE)
    (hres : ∀ g, pi1Res E FE (fE g) = g) (φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE)
    (w : HeightOneSpectrum (𝓞 E)) (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    {a : Pi1 E FE} (ha : a ∈ (pi1Res E FE).ker)
    (hc : ∀ g ∈ U, a * fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)) * a⁻¹ *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure) :
    a ∈ (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure := by
  refine mem_closure_commutator_of_tate_fixed hFE fE hres
    (fun g : U ↦ φE.autCongr (((SAV.Place.finite w).lift E).res g.1)) ?_ ha
    fun g ↦ hc g.1 g.2
  intro p _ t ht
  exact local_tate_fixed_zero hFE.jacobian φE w U p t fun g hg ↦ ht ⟨g, hg⟩

end SectionConjecture.PartI
