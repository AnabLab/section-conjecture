import Mathlib.Algebra.Module.PID
import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Length
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Euler
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.FiberBC
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.NumberTheory.Transcendence.Geo.Cx.RBCPrincipal
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC

/-!
# The Euler characteristic of `𝒪` on the two fibres over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `t`, residue field `k₀` and fraction field
`K`, and let `𝒳` be proper and flat over `R`, with `H^i = H^i(𝒳, 𝒪)` (finitely generated
`R`-modules). The proof of `euler_eq` (N4 of the split of S1, #1977) runs in the cohomology
`ModSh.H` with which `ModSh.euler` is defined.

* Generic fibre: flat base change gives `h^i(𝒳_K, 𝒪) = rank_R H^i` (`h_generic`).
* Special fibre: derived base change along `R → R/t` gives the long exact sequence
  `H^i --t--> H^i → H^i(𝒳_{k₀}, 𝒪) → H^{i+1} --t--> H^{i+1}`, hence
  `h^i(𝒳_{k₀}, 𝒪) = ℓ(H^i/tH^i) + ℓ(H^{i+1}[t])` (`h_residue`); a change of field passes from
  `k₀` to any field `κ` under `R` (`h_special`).
* Over a discrete valuation ring, `ℓ(M/tM) = ℓ(M[t]) + rank M` for `M` finitely generated
  (`length_coker_eq`), and the alternating sums telescope (`sum_alternating`).
-/

noncomputable section

open Module Pointwise TensorProduct

namespace SectionConjecture.Standard.EulerSpecialFibre

variable {R : Type} [CommRing R]

section General

variable {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (t : R)

/-- `t • M` is the range of multiplication by `t`. -/
lemma smul_top_eq_range :
    (t • ⊤ : Submodule R M) = LinearMap.range (LinearMap.lsmul R M t) := by
  ext x
  simp [Submodule.mem_smul_pointwise_iff_exists, eq_comm]

/-- The length of `M/tM` only depends on `M` up to isomorphism. -/
lemma length_coker_congr (e : M ≃ₗ[R] N) :
    length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) =
      length R (N ⧸ LinearMap.range (LinearMap.lsmul R N t)) := by
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
  rw [← smul_top_eq_range, ← smul_top_eq_range, Submodule.map_pointwise_smul,
    Submodule.map_top, LinearEquiv.range]

/-- The length of `M[t]` only depends on `M` up to isomorphism. -/
lemma length_ker_congr (e : M ≃ₗ[R] N) :
    length R (LinearMap.ker (LinearMap.lsmul R M t)) =
      length R (LinearMap.ker (LinearMap.lsmul R N t)) := by
  refine (e.submoduleMap _ |>.trans (LinearEquiv.ofEq _ _ ?_)).length_eq
  ext x
  simp only [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.lsmul_apply]
  rw [← map_smul, e.symm.map_eq_zero_iff]

/-- `(M × N)/t(M × N)` has the length of `M/tM` plus that of `N/tN`. -/
lemma length_coker_prod :
    length R ((M × N) ⧸ LinearMap.range (LinearMap.lsmul R (M × N) t)) =
      length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) +
        length R (N ⧸ LinearMap.range (LinearMap.lsmul R N t)) := by
  let p := LinearMap.range (LinearMap.lsmul R M t)
  let q := LinearMap.range (LinearMap.lsmul R N t)
  have hs : Function.Surjective (p.mkQ.prodMap q.mkQ) :=
    Prod.map_surjective.mpr ⟨p.mkQ_surjective, q.mkQ_surjective⟩
  have hk : LinearMap.ker (p.mkQ.prodMap q.mkQ) =
      LinearMap.range (LinearMap.lsmul R (M × N) t) := by
    rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ]
    ext x
    simp [p, q, Prod.ext_iff]
  rw [← Module.length_prod]
  exact ((Submodule.quotEquivOfEq _ _ hk).symm.trans
    ((p.mkQ.prodMap q.mkQ).quotKerEquivOfSurjective hs)).length_eq

/-- `(M × N)[t]` has the length of `M[t]` plus that of `N[t]`. -/
lemma length_ker_prod :
    length R (LinearMap.ker (LinearMap.lsmul R (M × N) t)) =
      length R (LinearMap.ker (LinearMap.lsmul R M t)) +
        length R (LinearMap.ker (LinearMap.lsmul R N t)) := by
  rw [← Module.length_prod]
  refine LinearEquiv.length_eq
    { toFun x := (⟨x.1.1, by
          have h := x.2
          simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, Prod.ext_iff] at h ⊢
          exact h.1⟩,
        ⟨x.1.2, by
          have h := x.2
          simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, Prod.ext_iff] at h ⊢
          exact h.2⟩)
      invFun y := ⟨(y.1.1, y.2.1), by
        have h1 := y.1.2
        have h2 := y.2.2
        simp only [LinearMap.mem_ker, LinearMap.lsmul_apply] at h1 h2 ⊢
        simp [h1, h2]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv _ := rfl
      right_inv _ := rfl }

/-- For a module of finite length, multiplication by `t` has kernel and cokernel of the same
length. -/
lemma length_coker_eq_length_ker (h : length R M ≠ ⊤) :
    length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) =
      length R (LinearMap.ker (LinearMap.lsmul R M t)) := by
  let τ := LinearMap.lsmul R M t
  have h1 : length R M = length R (LinearMap.ker τ) + length R (LinearMap.range τ) :=
    length_eq_add_of_exact (LinearMap.ker τ).subtype τ.rangeRestrict (Submodule.subtype_injective _)
      τ.surjective_rangeRestrict (by
        rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
  have h2 : length R M = length R (LinearMap.range τ) + length R (M ⧸ LinearMap.range τ) :=
    length_eq_add_of_exact (LinearMap.range τ).subtype (LinearMap.range τ).mkQ
      (Submodule.subtype_injective _) (Submodule.mkQ_surjective _) (by
        rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype])
  rw [h1, add_comm] at h2
  have hr : length R (LinearMap.range τ) ≠ ⊤ := by
    intro e; rw [h1, e] at h; simp at h
  exact (WithTop.add_left_cancel hr h2).symm

end General

section DVR

variable [IsDomain R] [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)
variable (M : Type) [AddCommGroup M] [Module R M]

/-- Over a discrete valuation ring, `R/(p^e)` has length `e` for `p` irreducible. -/
lemma length_quotient_span_pow {p : R} (hp : Irreducible p) (e : ℕ) :
    length R (R ⧸ R ∙ p ^ e) = e := by
  have : (R ∙ p ^ e : Submodule R R) = IsLocalRing.maximalIdeal R ^ e := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer p).mp hp, Ideal.span_singleton_pow]
  rw [this, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- A finitely generated torsion module over a discrete valuation ring has finite length. -/
lemma length_ne_top_of_isTorsion [Module.Finite R M] (h : IsTorsion R M) : length R M ≠ ⊤ := by
  obtain ⟨ι, _, p, hp, e, ⟨φ⟩⟩ := Module.equiv_directSum_of_isTorsion h
  rw [φ.length_eq, (DirectSum.linearEquivFunOnFintype R ι _).length_eq,
    Module.length_pi_of_fintype]
  simp [length_quotient_span_pow (hp _)]

omit [IsDiscreteValuationRing R] in
include ht in
/-- On a torsion-free module, multiplication by `t ≠ 0` has no kernel. -/
lemma length_ker_eq_zero [IsTorsionFree R M] :
    length R (LinearMap.ker (LinearMap.lsmul R M t)) = 0 := by
  rw [Module.length_eq_zero_iff]
  constructor
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  simp only [LinearMap.mem_ker, LinearMap.lsmul_apply, smul_eq_zero, ht.ne_zero, false_or] at hx hy
  subst hx hy
  rfl

include ht in
/-- For a free module of finite rank over a discrete valuation ring, `M/tM` has length
`rank M`. -/
lemma length_coker_eq_finrank [Module.Free R M] [Module.Finite R M] :
    length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) = finrank R M := by
  have hm : IsLocalRing.maximalIdeal R • (⊤ : Submodule R M) =
      LinearMap.range (LinearMap.lsmul R M t) := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht,
      Submodule.ideal_span_singleton_smul, smul_top_eq_range]
  rw [← ((TensorProduct.quotTensorEquivQuotSMul M _).trans
    (Submodule.quotEquivOfEq _ _ hm)).length_eq,
    Module.length_eq_of_surjective (S := R)
      (R := R ⧸ IsLocalRing.maximalIdeal R) Ideal.Quotient.mk_surjective]
  let := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
  refine (Module.length_eq_finrank (R ⧸ IsLocalRing.maximalIdeal R) _).trans ?_
  rw [Module.finrank_baseChange]

include ht in
/-- For a finitely generated module `M` over a discrete valuation ring with uniformizer `t`,
`ℓ(M/tM) = ℓ(M[t]) + rank M`. Proof: split `M` as its torsion part, which has finite length,
times a free module. -/
theorem length_coker_eq [Module.Finite R M] :
    length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) =
      length R (LinearMap.ker (LinearMap.lsmul R M t)) + finrank R M := by
  let T := Submodule.torsion R M
  let F := M ⧸ T
  obtain ⟨f, hf⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let e : (T × F) ≃ₗ[R] M := lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hf
  have hT : length R T ≠ ⊤ := length_ne_top_of_isTorsion T Submodule.torsion_isTorsion
  have hr : finrank R M = finrank R F := by
    rw [← Submodule.finrank_quotient_add_finrank T,
      (Submodule.torsion_isTorsion).finrank_eq_zero, add_zero]
  rw [← length_coker_congr t e, ← length_ker_congr t e, length_coker_prod, length_ker_prod,
    length_coker_eq_length_ker t hT, length_ker_eq_zero ht F, length_coker_eq_finrank ht F, hr,
    add_zero]

include ht in
/-- For a finitely generated module `M` over a discrete valuation ring with uniformizer `t`,
`M/tM` has finite length. -/
lemma length_coker_ne_top [Module.Finite R M] :
    length R (M ⧸ LinearMap.range (LinearMap.lsmul R M t)) ≠ ⊤ := by
  let T := Submodule.torsion R M
  let F := M ⧸ T
  obtain ⟨f, hf⟩ := Module.projective_lifting_property T.mkQ LinearMap.id T.mkQ_surjective
  let e : (T × F) ≃ₗ[R] M := lequivProdOfRightSplitExact T.injective_subtype
    (by rw [Submodule.range_subtype, Submodule.ker_mkQ]) hf
  have hT : length R T ≠ ⊤ := length_ne_top_of_isTorsion T Submodule.torsion_isTorsion
  rw [← length_coker_congr t e, length_coker_prod, length_coker_eq_length_ker t hT,
    length_coker_eq_finrank ht F]
  refine WithTop.add_ne_top.mpr ⟨ne_top_of_le_ne_top hT ?_, ENat.natCast_ne_top _⟩
  exact Module.length_le_of_injective _ (LinearMap.ker _).injective_subtype

end DVR

section Exact

variable {A A' V : Type} [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup V] [Module R V]

/-- In an exact sequence `A --t--> A --β--> V --δ--> A' --t--> A'`, the length of `V` is that of
`A/tA` plus that of `A'[t]`. -/
lemma length_eq_of_exact (t : R) (β : A →ₗ[R] V) (δ : V →ₗ[R] A')
    (h₁ : Function.Exact (LinearMap.lsmul R A t) β) (h₂ : Function.Exact β δ)
    (h₃ : Function.Exact δ (LinearMap.lsmul R A' t)) :
    length R V = length R (A ⧸ LinearMap.range (LinearMap.lsmul R A t)) +
      length R (LinearMap.ker (LinearMap.lsmul R A' t)) := by
  rw [length_eq_add_of_exact (LinearMap.ker δ).subtype δ.rangeRestrict
    (Submodule.subtype_injective _) δ.surjective_rangeRestrict (by
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])]
  congr 1
  · exact ((LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h₂)).trans
      (β.quotKerEquivRange.symm.trans
        (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp h₁)))).length_eq
  · exact (LinearEquiv.ofEq _ _ (LinearMap.exact_iff.mp h₃).symm).length_eq

end Exact

/-- The alternating sum identity behind the comparison of the two fibres. -/
lemma sum_alternating {v c k r : ℕ → ℤ} (hv : ∀ i, v i = c i + k (i + 1))
    (hc : ∀ i, c i = k i + r i) (n : ℕ) :
    ∑ i ∈ Finset.range n, (-1) ^ i * v i =
      ∑ i ∈ Finset.range n, (-1) ^ i * r i + k 0 - (-1) ^ n * k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, hv, hc, pow_succ]
    ring

section Cx

open OAI.NumberTheory.Transcendence

variable [IsDomain R] [IsDiscreteValuationRing R] {t : R} (ht : Irreducible t)
  {C C₀ : Cx.{0}} [C.Scalar R] [C₀.Scalar (IsLocalRing.ResidueField R)] {β : C ⟶ₖ C₀}

include ht in
/-- The residue map of a discrete valuation ring is a quotient by a regular element, the
uniformizer. -/
lemma principal_residue :
    Cx.Principal (algebraMap R (IsLocalRing.ResidueField R)) t where
  surj := IsLocalRing.ResidueField.algebraMap_eq (R := R) ▸ IsLocalRing.residue_surjective
  ker := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ker_residue,
      (IsDiscreteValuationRing.irreducible_iff_uniformizer t).mp ht]
  regular := IsRegular.of_ne_zero ht.ne_zero

include ht in
/-- For a complex `C` over a discrete valuation ring and a derived base change `β : C → C₀` to the
residue field, `H^i(C₀)` has the length of `H^i(C)/t` plus that of `H^{i+1}(C)[t]`. -/
lemma length_H_eq (hβ : β.RBC (algebraMap R (IsLocalRing.ResidueField R))) (i : ℤ) :
    letI := Module.compHom (C₀.H i) (algebraMap R (IsLocalRing.ResidueField R))
    length R (C₀.H i) = length R (C.H i ⧸ LinearMap.range (LinearMap.lsmul R (C.H i) t)) +
      length R (LinearMap.ker (LinearMap.lsmul R (C.H (i + 1)) t)) := by
  let := Module.compHom (C₀.H i) (algebraMap R (IsLocalRing.ResidueField R))
  have hp := principal_residue ht
  have s := (hβ.principal hp).les
  let β' : C.H i →ₗ[R] C₀.H i :=
    { toFun := β.H i
      map_add' := map_add _
      map_smul' := hβ.semi.H_smul }
  let δ' : C₀.H i →ₗ[R] C.H (i + 1) :=
    { toFun := (hβ.principal hp).δ rfl
      map_add' := map_add _
      map_smul' := hβ.principal_δ_smul hp rfl }
  exact length_eq_of_exact t β' δ' (s.mid i) (s.right rfl) (s.left rfl)

end Cx

section Fields

/-- The dimension of `K ⊗_R H` over the fraction field `K` is the rank of `H`. -/
lemma finrank_tensor_fractionRing (K H : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup H] [Module R H] :
    finrank K (K ⊗[R] H) = finrank R H := by
  rw [IsFractionRing.finrank_right_eq R K,
    IsLocalizedModule.finrank_eq (nonZeroDivisors R) (TensorProduct.mk R K H 1) le_rfl]

/-- For a vector space `V` over a quotient field `k` of `R`, the dimension over `k` is the length
over `R`, if the latter is finite. -/
lemma finrank_eq_length {k V : Type} [Field k] [Algebra R k]
    (hs : Function.Surjective (algebraMap R k)) [AddCommGroup V] [Module k V] [Module R V]
    [IsScalarTower R k V] (h : length R V ≠ ⊤) :
    (finrank k V : ℕ∞) = length R V := by
  rw [Module.length_eq_of_surjective (S := R) (R := k) hs] at h ⊢
  have : IsFiniteLength k V := Module.length_ne_top_iff.mp h
  have : IsNoetherian k V := (isFiniteLength_iff_isNoetherian_isArtinian.mp this).1
  exact (Module.length_eq_finrank k V).symm

end Fields

section Geometry

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

variable [IsDomain R] [IsDiscreteValuationRing R] (𝒳 : SFT (Spec (.of R)))

/-- The special fibre over the residue field: `h^i(𝒳_{k₀}, 𝒪) = ℓ(H^i/tH^i) + ℓ(H^{i+1}[t])`. -/
lemma h_residue [IsProper 𝒳.π] [Flat 𝒳.π] {t : R} (ht : Irreducible t) (i : ℤ) :
    letI := (𝒳.X.𝒪.free Unit).scalar 𝒳.π.spSections
    (((𝒳.X.𝒪.free Unit).pb (pullback.fst 𝒳.π
        (Sp.map (algebraMap R (IsLocalRing.ResidueField R))))).h
      (pullback.snd 𝒳.π (Sp.map (algebraMap R (IsLocalRing.ResidueField R)))) i : ℕ∞) =
      length R ((𝒳.X.𝒪.free Unit).H i ⧸
        LinearMap.range (LinearMap.lsmul R ((𝒳.X.𝒪.free Unit).H i) t)) +
      length R (LinearMap.ker (LinearMap.lsmul R ((𝒳.X.𝒪.free Unit).H (i + 1)) t)) := by
  let M := 𝒳.X.𝒪.free Unit
  let σ₀ := algebraMap R (IsLocalRing.ResidueField R)
  let := M.scalar 𝒳.π.spSections
  let N := M.pb (pullback.fst 𝒳.π (Sp.map σ₀))
  let := N.scalar (pullback.snd 𝒳.π (Sp.map σ₀)).spSections
  have hv := RingSh.vb_free 𝒳.X.𝒪 Unit
  have hβ := (M.isBC_unit (pullback.fst 𝒳.π (Sp.map σ₀))).rbc
    (IsPullback.of_hasPullback 𝒳.π (Sp.map σ₀)) hv.qc (hv.flatOver 𝒳.π)
  have e := length_H_eq ht hβ i
  have fin : ∀ j, Module.Finite R (M.H j) := fun j => hv.fp.finite_H 𝒳.π j
  have h1 := length_coker_ne_top ht (M.H i)
  have h2 : length R (LinearMap.ker (LinearMap.lsmul R (M.H (i + 1)) t)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (length_coker_ne_top ht (M.H (i + 1))) ?_
    rw [length_coker_eq ht]
    exact le_self_add
  let := Module.compHom (N.H i) σ₀
  have : IsScalarTower R (IsLocalRing.ResidueField R) (N.H i) :=
    .of_algebraMap_smul fun _ _ => rfl
  rw [ModSh.h, finrank_eq_length IsLocalRing.residue_surjective]
  · exact e
  · rw [e]
    exact WithTop.add_ne_top.mpr ⟨h1, h2⟩

/-- The generic fibre: `h^i(𝒳_K, 𝒪) = rank_R H^i(𝒳, 𝒪)`, by flat base change. -/
lemma h_generic {K : Type} [Field K] [Algebra R K] [IsFractionRing R K] (i : ℤ) :
    letI := (𝒳.X.𝒪.free Unit).scalar 𝒳.π.spSections
    (RingSh.free (pullback 𝒳.π (Sp.map (algebraMap R K))).𝒪 Unit).h
      (pullback.snd 𝒳.π (Sp.map (algebraMap R K))) i =
      finrank R ((𝒳.X.𝒪.free Unit).H i) := by
  let M := 𝒳.X.𝒪.free Unit
  let σ := algebraMap R K
  let p := pullback.fst 𝒳.π (Sp.map σ)
  rw [← (ModSh.pbFree Unit p).h_eq]
  let := M.scalar 𝒳.π.spSections
  let N := M.pb p
  let := N.scalar (pullback.snd 𝒳.π (Sp.map σ)).spSections
  have hv := RingSh.vb_free 𝒳.X.𝒪 Unit
  have flat : σ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat K (nonZeroDivisors R))
  have hb := (QC.flatBC (IsPullback.of_hasPullback 𝒳.π (Sp.map σ)) flat).module (M.unit p) hv.qc
    (M.isBC_unit p) i
  obtain ⟨e, -⟩ := hb.exists_equiv rfl
  rw [ModSh.h, ← e.finrank_eq, finrank_tensor_fractionRing]

/-- A special fibre over any field `κ` under `R` has the dimensions of cohomology of the fibre
over the residue field. -/
lemma h_special {κ : Type} [Field κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R) (i : ℤ) :
    (RingSh.free (pullback 𝒳.π (Sp.map φ)).𝒪 Unit).h (pullback.snd 𝒳.π (Sp.map φ)) i =
      ((𝒳.X.𝒪.free Unit).pb (pullback.fst 𝒳.π
        (Sp.map (algebraMap R (IsLocalRing.ResidueField R))))).h
      (pullback.snd 𝒳.π (Sp.map (algebraMap R (IsLocalRing.ResidueField R)))) i := by
  let σ₀ := algebraMap R (IsLocalRing.ResidueField R)
  let ι : IsLocalRing.ResidueField R →+* κ :=
    Ideal.Quotient.lift _ φ fun a ha => by rwa [← RingHom.mem_ker, hφ]
  have hι : ι.comp σ₀ = φ := RingHom.ext fun _ => rfl
  let Y₀ := 𝒳.baseChange (Sp.map σ₀)
  have w : pullback.fst 𝒳.π (Sp.map φ) ≫ 𝒳.π =
      (pullback.snd 𝒳.π (Sp.map φ) ≫ Sp.map ι) ≫ Sp.map σ₀ := by
    rw [Category.assoc, ← Sp.map_comp, hι]
    exact pullback.condition
  have : CompactSpace ↥(pullback 𝒳.π (Sp.map σ₀)) := inferInstanceAs (CompactSpace Y₀.X)
  have : QuasiSeparatedSpace ↥(pullback 𝒳.π (Sp.map σ₀)) :=
    inferInstanceAs (QuasiSeparatedSpace Y₀.X)
  let p : pullback 𝒳.π (Sp.map φ) ⟶ pullback 𝒳.π (Sp.map σ₀) := pullback.lift _ _ w
  have sq : IsPullback p (pullback.snd 𝒳.π (Sp.map φ)) (pullback.snd 𝒳.π (Sp.map σ₀))
      (Sp.map ι) := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback 𝒳.π _)
    rw [pullback.lift_fst, ← Sp.map_comp, hι]
    exact IsPullback.of_hasPullback 𝒳.π _
  rw [← (ModSh.pbFree Unit p).h_eq, ModSh.h_pb sq (RingSh.vb_free _ Unit).qc,
    ← (ModSh.pbFree Unit (pullback.fst 𝒳.π (Sp.map σ₀))).h_eq]

/-- Let `R` be a discrete valuation ring with fraction field `K` and `𝒳` a proper flat scheme over
`R`. Then the Euler characteristic of `𝒪` is the same on the special fibre, base changed along
some `φ : R → κ` to a field with `ker φ` the maximal ideal, and on the generic fibre. -/
theorem euler_eq {K : Type} [Field K] [Algebra R K] [IsFractionRing R K]
    [IsProper 𝒳.π] [Flat 𝒳.π] {κ : Type} [Field κ] (φ : R →+* κ)
    (hφ : RingHom.ker φ = IsLocalRing.maximalIdeal R) :
    (RingSh.free (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).X.𝒪 Unit).euler
        (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).π =
      (RingSh.free (𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).X.𝒪 Unit).euler
        (𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).π := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  let σ₀ := algebraMap R (IsLocalRing.ResidueField R)
  let M := 𝒳.X.𝒪.free Unit
  let Y₀ := 𝒳.baseChange (Sp.map σ₀)
  let YK := 𝒳.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  let h₀ : ℤ → ℕ := fun i => (M.pb (pullback.fst 𝒳.π (Sp.map σ₀))).h
    (pullback.snd 𝒳.π (Sp.map σ₀)) i
  let hK : ℤ → ℕ := fun i => (RingSh.free YK.X.𝒪 Unit).h YK.π i
  have := Y₀.π.noetherian_dom
  have := YK.π.noetherian_dom
  obtain ⟨d₀, hd₀⟩ := Y₀.π.exists_krullDim_le
  obtain ⟨dK, hdK⟩ := YK.π.exists_krullDim_le
  have v₀ : ∀ i : ℤ, (d₀ : ℤ) < i → h₀ i = 0 := fun i hi => by
    simp only [h₀]
    rw [(ModSh.pbFree Unit (pullback.fst 𝒳.π (Sp.map σ₀))).h_eq]
    exact ModSh.h_vanish (f := Y₀.π) (M := Y₀.X.𝒪.free Unit) (hd := hd₀) (hi := hi)
  have vK : ∀ i : ℤ, (dK : ℤ) < i → hK i = 0 := fun i hi => ModSh.h_vanish _ _ hdK hi
  let D := d₀ + dK + 2
  let := M.scalar 𝒳.π.spSections
  have hv := RingSh.vb_free 𝒳.X.𝒪 Unit
  have fin : ∀ j, Module.Finite R (M.H j) := fun j => hv.fp.finite_H 𝒳.π j
  let cE : ℤ → ℕ∞ := fun j =>
    length R (M.H j ⧸ LinearMap.range (LinearMap.lsmul R (M.H j) t))
  let kE : ℤ → ℕ∞ := fun j => length R (LinearMap.ker (LinearMap.lsmul R (M.H j) t))
  have hc : ∀ j, cE j = kE j + finrank R (M.H j) := fun j => length_coker_eq ht (M.H j)
  have hcfin : ∀ j, cE j ≠ ⊤ := fun j => length_coker_ne_top ht (M.H j)
  have hkfin : ∀ j, kE j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hcfin j) ((hc j).symm ▸ le_self_add)
  have hres : ∀ j, (h₀ j : ℕ∞) = cE j + kE (j + 1) := h_residue 𝒳 ht
  have hgen : ∀ j, hK j = finrank R (M.H j) := h_generic 𝒳
  have k₀ : kE 0 = 0 := by
    have e := hres (-1)
    rw [show h₀ (-1) = 0 from ModSh.h_neg _ _ (by norm_num), show (-1 : ℤ) + 1 = 0 by norm_num]
      at e
    exact (add_eq_zero.mp e.symm).2
  have kD : kE D = 0 := by
    have e := hres (D - 1)
    rw [show h₀ (D - 1) = 0 from v₀ _ (by omega), show (D : ℤ) - 1 + 1 = D by ring] at e
    exact (add_eq_zero.mp e.symm).2
  have eκ : ∀ i, (RingSh.free (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).X.𝒪 Unit).h
      (𝒳.baseChange (Spec.map (CommRingCat.ofHom φ))).π i = h₀ i := h_special 𝒳 φ hφ
  rw [ModSh.euler_eq_sum_of_vanish _ D (fun i hi => (eκ i).trans (v₀ i (by omega))),
    ModSh.euler_eq_sum_of_vanish (M := RingSh.free YK.X.𝒪 Unit) YK.π D
      (fun i hi => vK i (by omega))]
  simp_rw [eκ]
  have key := sum_alternating (v := fun i : ℕ => (h₀ i : ℤ)) (c := fun i => ((cE i).toNat : ℤ))
    (k := fun i => ((kE i).toNat : ℤ)) (r := fun i => (hK i : ℤ)) (fun i => by
      have e := congrArg ENat.toNat (hres i)
      rw [ENat.toNat_natCast, ENat.toNat_add (hcfin i) (hkfin _)] at e
      simp only [e, Nat.cast_add, Nat.cast_one]) (fun i => by
      have e := congrArg ENat.toNat (hc i)
      rw [ENat.toNat_add (hkfin i) (ENat.natCast_ne_top _), ENat.toNat_natCast, ← hgen] at e
      simp only [e, Nat.cast_add]) D
  simp only [k₀, kD, ENat.toNat_zero, CharP.cast_eq_zero, mul_zero, add_zero,
    sub_zero] at key
  exact key

end Geometry

end SectionConjecture.Standard.EulerSpecialFibre
