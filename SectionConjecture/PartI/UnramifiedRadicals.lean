import SectionConjecture.PartI.PointKummer

/-!
# Unramified radicals and geometric Abel points

For draft Lemma 9.3 (`lem:fibre`), linear independence of distinct field embeddings gives
a radical detecting any nontrivial element of a finite abelian geometric quotient.
To pass from a geometric Abel map to an arithmetic point, sum the finite orbit of its
generic value. The sum is a positive multiple of the original value up to translation
by a constant.
-/

namespace SectionConjecture

/-- Hilbert 90 for an open-kernel character of a closed geometric subgroup. Weighting
the embeddings of the kernel's fixed field by the inverse character gives an
eigenvector. This is the radical step for draft Lemma 9.3 (`lem:fibre`). -/
theorem exists_geometric_eigenvector {K F : Type}
    [Field K] [Field F] [Algebra K F] [NumberField K]
    (G : Subgroup Gal(Ω F / F)) (hclosed : IsClosed (G : Set Gal(Ω F / F)))
    (hG : G ≤ (res K F).ker) (χ : G →* (Kbar K F)ˣ) (hχ : IsOpen (χ.ker : Set G)) :
    ∃ x : Ω F, x ≠ 0 ∧ ∀ g : G, g.val x = ((χ g : Kbar K F) : Ω F) * x := by
  classical
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : T2Space Gal(Ω F / F) := krullTopology_t2
  let : CompactSpace G := isCompact_iff_compactSpace.mp hclosed.isCompact
  let N := χ.ker.map G.subtype
  have hN : IsClosed (N : Set Gal(Ω F / F)) :=
    ((Subgroup.isClosed_of_isOpen χ.ker hχ).isCompact.image continuous_subtype_val).isClosed
  let E := IntermediateField.fixedField N
  have hEN : E.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField ⟨N, hN⟩
  let Q := G ⧸ χ.ker
  let : Finite Q := Subgroup.quotient_finite_of_isOpen χ.ker hχ
  let : Fintype Q := Fintype.ofFinite Q
  let q : G →* Q := QuotientGroup.mk' χ.ker
  have hq : Function.Surjective q := QuotientGroup.mk_surjective
  let rep := Function.surjInv hq
  have hrep (a : Q) : q (rep a) = a := Function.surjInv_eq hq a
  have hNmem (g : G) : (g : Gal(Ω F / F)) ∈ N ↔ g ∈ χ.ker := by
    constructor
    · rintro ⟨a, ha, he⟩
      exact (Subtype.ext he : a = g) ▸ ha
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hEval (g h : G) : (∀ x : E, g.val x = h.val x) ↔ q g = q h := by
    have he : (q g = q h) ↔ h⁻¹ * g ∈ χ.ker := eq_comm.trans QuotientGroup.eq
    rw [he, ← hNmem, ← hEN, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hh x hx
      change h.val.symm (g.val x) = x
      rw [hh ⟨x, hx⟩, AlgEquiv.symm_apply_apply]
    · intro hh x
      have hx := hh x x.2
      change h.val.symm (g.val x) = (x : Ω F) at hx
      have hx' := congrArg h.val hx
      rwa [AlgEquiv.apply_symm_apply] at hx'
  let em (a : Q) : E →* Ω F := ((rep a).val.toRingHom.comp E.val.toRingHom).toMonoidHom
  have hem : Function.Injective em := by
    intro a b hab
    have h := (hEval (rep a) (rep b)).mp (DFunLike.congr_fun hab)
    rwa [hrep, hrep] at h
  have hind : LinearIndependent (Ω F) (fun a : Q ↦ (em a : E → Ω F)) :=
    (linearIndependent_monoidHom E (Ω F)).comp em hem
  let χQ : Q →* (Kbar K F)ˣ := QuotientGroup.lift χ.ker χ le_rfl
  let ψ : Q →* (Ω F)ˣ := (Units.map (Kbar K F).val.toMonoidHom).comp χQ
  let v (a : Q) : Ω F := ((ψ a)⁻¹ : (Ω F)ˣ)
  have hw : ∃ y : E, (∑ a, v a * em a y) ≠ 0 := by
    by_contra! hh
    have hz : (∑ a, v a • (em a : E → Ω F)) = 0 := by
      ext y
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hh y
    exact Units.ne_zero (ψ 1)⁻¹
      ((linearIndependent_iff'.mp hind) Finset.univ v hz 1 (Finset.mem_univ _))
  have hvfix (g : G) (a : Q) : g.val (v a) = v a := by
    change g.val (((χQ a)⁻¹ : (Kbar K F)ˣ) : Kbar K F) =
      ((((χQ a)⁻¹ : (Kbar K F)ˣ) : Kbar K F) : Ω F)
    rw [← res_apply_coe K F, MonoidHom.mem_ker.mp (hG g.2)]
    rfl
  have htransport (g : G) (a : Q) (y : E) :
      g.val (em a y) = em (q g * a) y := by
    apply (hEval (g * rep a) (rep (q g * a))).mpr _ y
    rw [map_mul, hrep, hrep]
  have hv (g : G) (a : Q) : v a = (ψ (q g) : Ω F) * v (q g * a) := by
    exact congrArg (fun u : (Ω F)ˣ ↦ (u : Ω F))
      (show (ψ a)⁻¹ = ψ (q g) * (ψ (q g * a))⁻¹ from by
        rw [map_mul, mul_comm (ψ (q g)) (ψ a), mul_inv_rev, mul_inv_cancel_left])
  obtain ⟨y, hy⟩ := hw
  refine ⟨∑ a, v a * em a y, hy, fun g ↦ ?_⟩
  change g.val (∑ a, v a * em a y) = (ψ (q g) : Ω F) * ∑ a, v a * em a y
  calc
    _ = ∑ a, v a * em (q g * a) y := by simp only [map_sum, map_mul, hvfix, htransport]
    _ = (ψ (q g) : Ω F) * ∑ a, v (q g * a) * em (q g * a) y := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [hv g a, mul_assoc]
    _ = _ := congrArg (fun u ↦ (ψ (q g) : Ω F) * u)
      (Equiv.sum_comp (Equiv.mulLeft (q g)) (fun a ↦ v a * em a y))

/-- A finite abelian geometric quotient is detected by radicals of degree its order,
as needed for the Jacobian division test of draft Lemma 9.3 (`lem:fibre`). Separate a
nonidentity element by a character. A corresponding eigenvector is unramified and its
power is fixed by the geometric subgroup. -/
theorem eq_one_of_fixes_unramified_radicals {K F : Type} [Field K] [Field F] [Algebra K F]
    [NumberField K]
    (D : Subgroup (Pi1 K F))
    (hD : ∀ τ : Gal(Ω F / F), (τ : Pi1 K F) ∈ D → res K F τ = 1)
    (hclosed : IsClosed (D : Set (Pi1 K F)))
    {A : Type} [CommGroup A] [Finite A] (φ : D →* A) (hφ : IsOpen (φ.ker : Set D))
    (σ : Gal(Ω F / F)) (hσ : (σ : Pi1 K F) ∈ D)
    (hfix : ∀ x : Ω F, (∀ τ ∈ inertiaKernel K F, τ x = x) →
      (∀ τ : Gal(Ω F / F), (τ : Pi1 K F) ∈ D → τ (x ^ Nat.card A) = x ^ Nat.card A) →
      σ x = x) : φ ⟨σ, hσ⟩ = 1 := by
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have : CharZero (Kbar K F) := charZero_of_injective_algebraMap (algebraMap K _).injective
  by_contra hn
  obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity A (Kbar K F) hn
  let G := D.comap (QuotientGroup.mk' (inertiaKernel K F))
  have hGc : IsClosed (G : Set Gal(Ω F / F)) := hclosed.preimage QuotientGroup.continuous_mk
  have hG : G ≤ (res K F).ker := fun τ h ↦ hD τ h
  let q : G →* D := ((QuotientGroup.mk' (inertiaKernel K F)).comp G.subtype).codRestrict D
    (fun g ↦ g.property)
  have hc : Continuous q := (QuotientGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  let ψ := χ.comp (φ.comp q)
  have hψ : IsOpen (ψ.ker : Set G) := by
    refine Subgroup.isOpen_mono (show φ.ker.comap q ≤ ψ.ker from ?_) (hφ.preimage hc)
    intro g hg
    change χ (φ (q g)) = 1
    change φ (q g) = 1 at hg
    rw [hg, map_one]
  obtain ⟨x, hx, he⟩ := exists_geometric_eigenvector G hGc hG ψ hψ
  have hI (τ : Gal(Ω F / F)) (hτ : τ ∈ inertiaKernel K F) : τ x = x := by
    have hτ' : (τ : Pi1 K F) = 1 := (QuotientGroup.eq_one_iff _).mpr hτ
    let g : G := ⟨τ, show (τ : Pi1 K F) ∈ D by rw [hτ']; exact D.one_mem⟩
    have hq : q g = 1 := Subtype.ext hτ'
    have hψg : ψ g = 1 := by change χ (φ (q g)) = 1; rw [hq, map_one, map_one]
    change g.val x = x
    rw [he, hψg, Units.val_one, IntermediateField.coe_one, one_mul]
  have hpow (τ : Gal(Ω F / F)) (hτ : (τ : Pi1 K F) ∈ D) :
      τ (x ^ Nat.card A) = x ^ Nat.card A := by
    let g : G := ⟨τ, hτ⟩
    have hψg : ψ g ^ Nat.card A = 1 := by
      change χ (φ (q g)) ^ Nat.card A = 1
      rw [← map_pow, pow_card_eq_one', map_one]
    change g.val (x ^ Nat.card A) = x ^ Nat.card A
    rw [map_pow, he, mul_pow]
    have h1 := congrArg (fun u : (Kbar K F)ˣ ↦ ((u : Kbar K F) : Ω F)) hψg
    simp only [Units.val_pow_eq_pow_val, Units.val_one, IntermediateField.coe_pow,
      IntermediateField.coe_one] at h1
    rw [h1, one_mul]
  have h : ((ψ ⟨σ, hσ⟩ : Kbar K F) : Ω F) * x = 1 * x :=
    (he ⟨σ, hσ⟩).symm.trans ((hfix x hI hpow).trans (one_mul x).symm)
  exact hχ (Units.ext (Subtype.ext (mul_right_cancel₀ hx h)))

open scoped Topology

/-- On an affine chart, the images of finitely many generators determine the geometric
point. This gives local constancy of the orbit map used in the Abel tests of Lemma 9.3
(`lem:fibre`). -/
theorem isLocallyConstant_functionFieldOrbit {K F : Type} [Field K] [Field F] [Algebra K F]
    (J : SAV.AbVar K) (a : J.Point (Ω F)) :
    IsLocallyConstant (fun σ : Gal(Ω F / F) ↦ J.map (σ.toAlgHom.restrictScalars K) a) := by
  obtain ⟨C, f, rfl⟩ := AV.exists_chart a
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := K) (A := C.R)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
  have h : ∀ᶠ τ : Gal(Ω F / F) in 𝓝 σ, ∀ b ∈ S, τ (f b) = σ (f b) :=
    (Filter.eventually_all_finset S).mpr fun b _ ↦
      (isLocallyConstant_apply (f b)).eventually_eq σ
  filter_upwards [h] with τ hτ
  rw [AV.Chart.map_point, AV.Chart.map_point]
  exact congrArg C.point (AlgHom.ext_of_adjoin_eq_top hS fun b hb ↦ hτ b hb)

/-- For the geometric Abel map in Lemma 9.3 (`lem:fibre`), a point invariant under
the arithmetic subgroup modulo constant translations has an invariant positive multiple
up to a constant translation. Sum the distinct points of its finite orbit. -/
theorem exists_invariant_multiple {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField K]
    (J : SAV.AbVar K) (H : Subgroup (Pi1 K F)) (a : J.Point (Ω F))
    (ha : ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H → ∃ c : J.Point (Kbar K F),
      J.map (σ.toAlgHom.restrictScalars K) a = a + J.map (Kbar K F).val c) :
    ∃ (m : ℕ) (c : J.Point (Kbar K F)), 0 < m ∧
      ∀ σ : Gal(Ω F / F), (σ : Pi1 K F) ∈ H →
        J.map (σ.toAlgHom.restrictScalars K) (m • a + J.map (Kbar K F).val c) =
          m • a + J.map (Kbar K F).val c := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let G := H.comap (QuotientGroup.mk' (inertiaKernel K F))
  let orbit (σ : Gal(Ω F / F)) := J.map (σ.toAlgHom.restrictScalars K) a
  let S := Set.range (orbit ∘ (Subtype.val : G → Gal(Ω F / F)))
  let : Fintype S := ((isLocallyConstant_functionFieldOrbit J a).range_finite.subset
    (Set.range_comp_subset_range (Subtype.val : G → Gal(Ω F / F)) orbit)).fintype
  let m := Fintype.card S
  have hm : 0 < m := Fintype.card_pos_iff.mpr ⟨⟨a, ⟨(1 : G), J.map_id a⟩⟩⟩
  have htrans (y : S) : ∃ c : J.Point (Kbar K F), y.val = a + J.map (Kbar K F).val c := by
    obtain ⟨σ, hσ⟩ := y.property
    exact (ha σ.val σ.property).imp fun c h ↦ hσ.symm.trans h
  choose c hc using htrans
  let z := ∑ y : S, c y
  have hsum : (∑ y : S, y.val) = m • a + J.map (Kbar K F).val z := by
    calc
      _ = ∑ y : S, (a + J.map (Kbar K F).val (c y)) :=
        Finset.sum_congr rfl fun y _ ↦ hc y
      _ = _ := by simp [m, z, Finset.sum_add_distrib]
  refine ⟨m, z, hm, fun σ hσ ↦ ?_⟩
  let T (y : S) : S := ⟨J.map (σ.toAlgHom.restrictScalars K) y.val, by
    obtain ⟨τ, hτ⟩ := y.property
    refine ⟨⟨σ * τ.val, H.mul_mem hσ τ.property⟩, ?_⟩
    change orbit (σ * τ.val) = J.map (σ.toAlgHom.restrictScalars K) y.val
    rw [← hτ]
    exact J.map_comp (σ.toAlgHom.restrictScalars K) (τ.val.toAlgHom.restrictScalars K) a⟩
  have hT : Function.Injective T := fun _ _ h ↦
    Subtype.ext (J.map_injective _ (congrArg Subtype.val h))
  let η := Equiv.ofBijective T hT.bijective_of_finite
  rw [← hsum, map_sum]
  exact η.sum_comp Subtype.val

end SectionConjecture
