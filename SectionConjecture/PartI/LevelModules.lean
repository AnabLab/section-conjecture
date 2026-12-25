import SectionConjecture.PartI.IwasawaGood
import SectionConjecture.PartI.UniformRank
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# The finite levels as modules over the Iwasawa algebra

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.226–251). The group rings `ℤ_p[Γ/N]` and
`ℚ_p[Γ/N]` of a finite quotient are modules over `Λ = ℤ_p[[Γ]]` by left multiplication after
specialization, with the topology of their coefficients. The integral one is a good module, and it
is a lattice in the rational one: this gives the completed change of scalars and the
rationalization of the draft.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology PadicInt
open TauCeti.completedGroupAlgebra (of proj)

section Coeff

variable {S Q : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [Group Q]

/-- The coefficients of an element of a group ring, as a function. -/
def coeffFun (μ : MonoidAlgebra S Q) : Q → S := fun q ↦ μ.coeff q

/-- The coefficient map, as an additive homomorphism. -/
def coeffHom : MonoidAlgebra S Q →+ (Q → S) where
  toFun := coeffFun
  map_zero' := rfl
  map_add' x y := funext fun q ↦ by simp [coeffFun, MonoidAlgebra.coeff_add]

omit [TopologicalSpace S] [IsTopologicalRing S] [Group Q] in
theorem coeffFun_injective : Function.Injective (coeffFun (S := S) (Q := Q)) := fun _ _ h ↦
  MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ congrFun h q)

omit [TopologicalSpace S] [IsTopologicalRing S] [Group Q] in
theorem coeffFun_surjective [Finite Q] : Function.Surjective (coeffFun (S := S) (Q := Q)) :=
  fun f ↦ ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f), funext fun _ ↦ rfl⟩

theorem continuous_coeff_mul [Finite Q] {T : Type} [TopologicalSpace T]
    {f g : T → MonoidAlgebra S Q} (hf : ∀ q, Continuous fun t ↦ (f t).coeff q)
    (hg : ∀ q, Continuous fun t ↦ (g t).coeff q) (q : Q) :
    Continuous fun t ↦ (f t * g t).coeff q := by
  have := Fintype.ofFinite Q
  simp only [MonoidAlgebra.coeff_mul_apply_left]
  have (t : T) : (f t).coeff.sum (fun h r ↦ r * (g t).coeff (h⁻¹ * q)) =
      ∑ h : Q, (f t).coeff h * (g t).coeff (h⁻¹ * q) :=
    Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)
  simp only [this]
  exact continuous_finsetSum _ fun h _ ↦ (hf h).mul (hg _)

end Coeff

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ]

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

variable (p) in
/-- The rational group ring `ℚ_p[Γ/N]` as a `Λ`-module. -/
abbrev LevQ (N : OpenNormalSubgroup Γ) : Type := MonoidAlgebra ℚ_[p] (Γ ⧸ N.toSubgroup)

variable (p) in
/-- The integral group ring `ℤ_p[Γ/N]` as a `Λ`-module. -/
abbrev LevZ (N : OpenNormalSubgroup Γ) : Type := MonoidAlgebra ℤ_[p] (Γ ⧸ N.toSubgroup)

variable (N : OpenNormalSubgroup Γ)

scoped instance : Module Λ (LevQ p N) := Module.compHom _ (uniformRankSpecialization (p := p) N)
scoped instance : TopologicalSpace (LevQ p N) :=
  .induced (coeffFun (S := ℚ_[p]) (Q := Γ ⧸ N.toSubgroup)) inferInstance
scoped instance : Module Λ (LevZ p N) := Module.compHom _ (proj ℤ_[p] Γ N).toRingHom
scoped instance : TopologicalSpace (LevZ p N) :=
  .induced (coeffFun (S := ℤ_[p]) (Q := Γ ⧸ N.toSubgroup)) inferInstance

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem smul_levQ (r : Λ) (μ : LevQ p N) : r • μ = uniformRankSpecialization N r * μ := rfl

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem smul_levZ (r : Λ) (μ : LevZ p N) : r • μ = proj ℤ_[p] Γ N r * μ := rfl

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem isInducing_coeffQ :
    IsInducing (coeffFun (S := ℚ_[p]) (Q := Γ ⧸ N.toSubgroup) : LevQ p N → _) := ⟨rfl⟩

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem isInducing_coeffZ :
    IsInducing (coeffFun (S := ℤ_[p]) (Q := Γ ⧸ N.toSubgroup) : LevZ p N → _) := ⟨rfl⟩

scoped instance : IsTopologicalAddGroup (LevQ p N) :=
  (isInducing_coeffQ N).isTopologicalAddGroup (coeffHom (S := ℚ_[p]) (Q := Γ ⧸ N.toSubgroup))

scoped instance : IsTopologicalAddGroup (LevZ p N) :=
  (isInducing_coeffZ N).isTopologicalAddGroup (coeffHom (S := ℤ_[p]) (Q := Γ ⧸ N.toSubgroup))

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem continuous_coeff_uniformRankSpecialization (q : Γ ⧸ N.toSubgroup) :
    Continuous fun r : Λ ↦ (uniformRankSpecialization (p := p) N r).coeff q := by
  simp only [uniformRankSpecialization, RingHom.coe_comp, Function.comp_apply,
    MonoidAlgebra.coeff_mapRingHom]
  exact (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val).comp
    (completedGroupAlgebra.continuous_coeff_proj _ _ _ q)

scoped instance : ContinuousSMul Λ (LevQ p N) := by
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  refine ⟨(isInducing_coeffQ N).continuous_iff.mpr (continuous_pi fun q ↦ ?_)⟩
  exact continuous_coeff_mul (fun q ↦ (continuous_coeff_uniformRankSpecialization N q).comp
    continuous_fst) (fun q ↦ (continuous_apply q).comp ((isInducing_coeffQ N).continuous.comp
      continuous_snd)) q

scoped instance : ContinuousSMul Λ (LevZ p N) := by
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  refine ⟨(isInducing_coeffZ N).continuous_iff.mpr (continuous_pi fun q ↦ ?_)⟩
  exact continuous_coeff_mul (fun q ↦ (completedGroupAlgebra.continuous_coeff_proj _ _ _ q).comp
    continuous_fst) (fun q ↦ (continuous_apply q).comp ((isInducing_coeffZ N).continuous.comp
      continuous_snd)) q

/-- The coefficients of `ℤ_p[Γ/N]`, as a homeomorphism. -/
def coeffHomeoZ : LevZ p N ≃ₜ (Γ ⧸ N.toSubgroup → ℤ_[p]) :=
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  (Equiv.ofBijective _ ⟨coeffFun_injective, coeffFun_surjective⟩).toHomeomorphOfIsInducing
    (isInducing_coeffZ N)

/-- The coefficients of `ℚ_p[Γ/N]`, as a homeomorphism. -/
def coeffHomeoQ : LevQ p N ≃ₜ (Γ ⧸ N.toSubgroup → ℚ_[p]) :=
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  (Equiv.ofBijective _ ⟨coeffFun_injective, coeffFun_surjective⟩).toHomeomorphOfIsInducing
    (isInducing_coeffQ N)

scoped instance : CompactSpace (LevZ p N) := (coeffHomeoZ N).symm.compactSpace
scoped instance : T2Space (LevZ p N) := (coeffHomeoZ N).symm.t2Space

/-- The congruence filtration of `ℤ_p[Γ/N]`. -/
def levZFiltration (k : ℕ) : Submodule Λ (LevZ p N) where
  carrier := {μ | ∀ q, toZModPow k (μ.coeff q) = 0}
  add_mem' {μ ν} hμ hν q := by
    change toZModPow k ((μ + ν).coeff q) = 0
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, hμ q, hν q, add_zero]
  zero_mem' q := by
    change toZModPow k ((0 : LevZ p N).coeff q) = 0
    simp
  smul_mem' r μ hμ q := by
    have : MonoidAlgebra.mapRingHom _ (toZModPow (p := p) k) μ = 0 := by
      rw [← MonoidAlgebra.coeff_inj]
      ext q
      simpa [MonoidAlgebra.coeff_mapRingHom] using hμ q
    have h : MonoidAlgebra.mapRingHom _ (toZModPow (p := p) k)
        (proj ℤ_[p] Γ N r * μ) = 0 := by
      rw [map_mul, this, mul_zero]
    have h3 := congrArg (fun y ↦ y.coeff q) h
    rw [MonoidAlgebra.coeff_mapRingHom] at h3
    exact h3

/-- **`ℤ_p[Γ/N]` is a good `Λ`-module.** -/
theorem isGood_levZ : IsGood Λ p (LevZ p N) := by
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  refine ⟨inferInstance, inferInstance, levZFiltration N, ?_, fun k ↦ ?_, fun k l hkl μ hμ q ↦
    toZModPow_eq_zero_of_le hkl (hμ q), ?_, fun k ↦ ⟨k, fun μ q ↦ ?_⟩⟩
  · refine eq_top_iff.mpr fun μ _ q ↦ ?_
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  · have : (levZFiltration (p := p) N k : Set (LevZ p N)) = ⋂ q, (fun μ : LevZ p N ↦
        μ.coeff q) ⁻¹' (RingHom.ker (toZModPow (p := p) k) : Set ℤ_[p]) := by
      ext μ
      simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, RingHom.mem_ker]
      rfl
    rw [this]
    exact isOpen_iInter_of_finite fun q ↦ (isOpen_ker_toZModPow k).preimage
      ((continuous_apply q).comp (isInducing_coeffZ N).continuous)
  · intro W hW
    have hanti : Antitone (levZFiltration (p := p) N) := fun k l hkl μ hμ q ↦
      toZModPow_eq_zero_of_le hkl (hμ q)
    have hdir : Directed (· ≥ ·) fun k ↦ Filter.principal (levZFiltration (p := p) N k :
        Set (LevZ p N)) :=
      fun a b ↦ ⟨max a b, Filter.principal_mono.mpr (hanti (le_max_left _ _)),
        Filter.principal_mono.mpr (hanti (le_max_right _ _))⟩
    suffices h : (⨅ k, Filter.principal (levZFiltration (p := p) N k : Set (LevZ p N))) ≤ 𝓝 0 by
      obtain ⟨k, hk⟩ := (Filter.mem_iInf_of_directed hdir _).mp (h hW)
      exact ⟨k, Filter.mem_principal.mp hk⟩
    rw [(isInducing_coeffZ N).nhds_eq_comap, ← Filter.map_le_iff_le_comap]
    refine tendsto_pi_nhds.mpr fun q ↦ ?_
    intro W' hW'
    obtain ⟨m, hm⟩ := exists_ker_toZModPow_subset (p := p) (by simpa [coeffFun] using hW')
    exact Filter.mem_iInf_of_mem m (Filter.mem_principal.mpr fun μ hμ ↦ hm (hμ q))
  · change toZModPow k ((p ^ k • μ).coeff q) = 0
    rw [← Nat.cast_smul_eq_nsmul ℤ_[p], MonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul,
      map_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl, zero_mul]

/-- The lattice `ℤ_p[Γ/N] → ℚ_p[Γ/N]`. -/
def levIncl : LevZ p N →L[Λ] LevQ p N where
  toFun := MonoidAlgebra.mapRingHom _ (algebraMap ℤ_[p] ℚ_[p])
  map_add' := map_add _
  map_smul' r μ := by
    rw [smul_levZ, smul_levQ, map_mul]
    rfl
  cont := by
    have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
    refine (isInducing_coeffQ N).continuous_iff.mpr (continuous_pi fun q ↦ ?_)
    simp only [coeffFun, Function.comp_apply, MonoidAlgebra.coeff_mapRingHom]
    exact (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val).comp
      ((continuous_apply q).comp (isInducing_coeffZ N).continuous)

theorem coeffFun_levIncl (μ : LevZ p N) :
    coeffFun (levIncl N μ : MonoidAlgebra ℚ_[p] _) = fun q ↦ ((μ.coeff q : ℤ_[p]) : ℚ_[p]) := by
  funext q
  exact MonoidAlgebra.coeff_mapRingHom _ _ _

theorem isOpenEmbedding_levIncl : IsOpenEmbedding (levIncl (p := p) N) := by
  have h : IsOpenEmbedding (Pi.map fun _ : Γ ⧸ N.toSubgroup ↦ ((↑) : ℤ_[p] → ℚ_[p])) :=
    IsOpenEmbedding.piMap fun _ ↦ PadicInt.isOpenEmbedding_coe
  have e : ⇑(levIncl (p := p) N) = (coeffHomeoQ N).symm ∘
      (Pi.map fun _ : Γ ⧸ N.toSubgroup ↦ ((↑) : ℤ_[p] → ℚ_[p])) ∘ coeffHomeoZ N := by
    funext μ
    apply (coeffHomeoQ N).injective
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
    exact coeffFun_levIncl N μ
  rw [e]
  exact (coeffHomeoQ N).symm.isOpenEmbedding.comp (h.comp (coeffHomeoZ N).isOpenEmbedding)

/-- Multiplication by a scalar of `ℚ_p` on `ℚ_p[Γ/N]`. -/
def levScal (c : ℚ_[p]) : LevQ p N →L[Λ] LevQ p N where
  toFun μ := c • μ
  map_add' := smul_add c
  map_smul' r μ := by
    rw [smul_levQ, smul_levQ]
    exact (mul_smul_comm c _ _).symm
  cont := by
    refine (isInducing_coeffQ N).continuous_iff.mpr (continuous_pi fun q ↦ ?_)
    simp only [coeffFun, Function.comp_apply, MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    exact continuous_const.mul ((continuous_apply q).comp (isInducing_coeffQ N).continuous)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem levScal_comp (c c' : ℚ_[p]) : (levScal N c').comp (levScal N c) = levScal N (c' * c) := by
  refine ContinuousLinearMap.ext fun μ ↦ ?_
  exact smul_smul c' c μ

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem levScal_pow (c : ℚ_[p]) (a : ℕ) (μ : LevQ p N) : (levScal N c ^ a) μ = c ^ a • μ := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', pow_succ', mul_smul, ← ih]
    rfl

theorem levScal_levIncl (z : LevZ p N) :
    levScal N (p : ℚ_[p]) (levIncl N z) = levIncl N ((p : ℤ_[p]) • z) := by
  change (p : ℚ_[p]) • MonoidAlgebra.mapRingHom _ (algebraMap ℤ_[p] ℚ_[p]) z =
    MonoidAlgebra.mapRingHom _ (algebraMap ℤ_[p] ℚ_[p]) ((p : ℤ_[p]) • z)
  rw [← MonoidAlgebra.coeff_inj]
  ext q
  simp [MonoidAlgebra.coeff_mapRingHom]

theorem exists_levScal_pow_mem_range (y : LevQ p N) :
    ∃ a : ℕ, (levScal N (p : ℚ_[p]) ^ a) y ∈ Set.range (levIncl (p := p) N) := by
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have := Fintype.ofFinite (Γ ⧸ N.toSubgroup)
  let c : Γ ⧸ N.toSubgroup → ℚ_[p] := coeffFun y
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt ‖c‖
    (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  have hp : (0 : ℝ) < (p : ℝ) ^ a := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) a
  have hz (q : Γ ⧸ N.toSubgroup) : ‖(p : ℚ_[p]) ^ a * c q‖ ≤ 1 := by
    rw [norm_mul, Padic.norm_p_pow, zpow_neg, zpow_natCast, inv_mul_le_iff₀ hp, mul_one]
    exact (norm_le_pi_norm c q).trans ha.le
  obtain ⟨z, hz'⟩ := coeffFun_surjective (S := ℤ_[p]) (Q := Γ ⧸ N.toSubgroup)
    fun q ↦ ⟨(p : ℚ_[p]) ^ a * c q, hz q⟩
  refine ⟨a, z, coeffFun_injective ?_⟩
  rw [coeffFun_levIncl, levScal_pow]
  funext q
  have := congrFun hz' q
  simp only [coeffFun] at this
  rw [this]
  rfl

end SectionConjecture.PartI.BoundedModel
