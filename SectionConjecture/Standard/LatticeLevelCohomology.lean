import SectionConjecture.Standard.LatticeLevels
import SectionConjecture.Standard.SectionLongExact
import SectionConjecture.Standard.PadicQuotientCard
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The cohomology of a lattice and the orders of its levels

Let `G` be a compact group, `A : G → GL_d(ℤ_p)` a continuous integral matrix representation,
`T = ℤ_p^d` the lattice it acts on and `T_n = (ℤ/p^n)^d` its levels (`Standard/LatticeLevels`).
Suppose that all the groups `Hʲ(G, T_n)` are finite. Then, following J. Tate, *Relations between
`K₂` and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2:

* the sequence `0 → T → T → T_n → 0` of multiplication by `p^n` gives
  `Hⁱ(T)/p^n ↪ Hⁱ(T_n)`, with cokernel killed by `p^n` inside `Hⁱ⁺¹(T)`
  (`exists_pow_nsmul_eq_of_reduceCohomology_eq_zero`, `exists_connecting_reduce`);
* `Hⁱ(G, T)` is a finitely generated `ℤ_p`-module (`finite_continuousCohomology_intRep`): it is
  `p`-adically separated, by the inverse limit over the levels (`ContinuousCohomologyLimit`), and
  `Hⁱ(T)/p` is finite;
* for a `ℚ_p`-representation `W` in which `T` is a stable lattice, `dim Hⁱ(G, W)` is the rank of
  `Hⁱ(G, T)` (`finrank_continuousCohomology_eq_finrank_intRep`), since
  `Hⁱ(G, W) = Hⁱ(G, T) ⊗ ℚ_p` (`CohomologyRationalization`);
* so `#Hⁱ(G, T_n)` lies between `p^{n rᵢ}` and `C p^{n rᵢ}`, with `rᵢ` that rank and `C`
  independent of `n` (`exists_card_continuousCohomology_levelRep_le`).
-/

noncomputable section

namespace SectionConjecture.Standard.LatticeLevels

open CategoryTheory TauCeti TauCeti.ContCohomology Topology Module Matrix PartI

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {d : ℕ} (A : G →ₜ* Matrix (Fin d) (Fin d) ℤ_[p])

section Algebra

/-- A sequence `c J` of `p`-adic integers with `c (J + 1) ≡ c J` modulo `p^J` has a limit `a`,
with `a ≡ c J` modulo `p^J` for every `J`. -/
theorem exists_limit_padicInt (c : ℕ → ℤ_[p])
    (hc : ∀ J, ∃ e, c (J + 1) = c J + (p : ℤ_[p]) ^ J * e) :
    ∃ a : ℤ_[p], ∀ J, ∃ e, a = c J + (p : ℤ_[p]) ^ J * e := by
  have hk (J : ℕ) : PadicInt.toZModPow J (c (J + 1)) = PadicInt.toZModPow J (c J) := by
    obtain ⟨e, he⟩ := hc J
    rw [he, map_add, map_mul, map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self, zero_mul,
      add_zero]
  obtain ⟨a, ha⟩ := exists_padicInt_of_cast_succ (fun J ↦ PadicInt.toZModPow J (c J)) fun J ↦ by
    rw [← hk J, ← RingHom.comp_apply, PadicInt.zmod_cast_comp_toZModPow _ _ (Nat.le_succ J)]
  refine ⟨a, fun J ↦ ?_⟩
  have h : a - c J ∈ RingHom.ker (PadicInt.toZModPow (p := p) J) := by
    rw [RingHom.mem_ker, map_sub, ha, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h
  obtain ⟨e, he⟩ := h
  exact ⟨e, by rw [mul_comm, he, add_sub_cancel]⟩

/-- **Nakayama for a `p`-adically separated module.** A `ℤ_p`-module `M` with `M/pM` finite and
`⋂ₙ pⁿM = 0` is finitely generated. -/
theorem finite_of_separated {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    {Q : Type*} [AddCommGroup Q] [Finite Q] (π : M →+ Q) (hπ : ∀ x, π x = 0 ↔ ∃ y, p • y = x)
    (hsep : ∀ x : M, (∀ n, ∃ y, p ^ n • y = x) → x = 0) : Module.Finite ℤ_[p] M := by
  classical
  let ι := Set.range π
  have : Fintype ι := Fintype.ofFinite _
  have hlift (q : ι) : ∃ m, π m = q := q.2
  choose s hs using hlift
  let Φ (c : ι → ℤ_[p]) : M := ∑ i, c i • s i
  have hΦadd (c c' : ι → ℤ_[p]) : Φ (c + c') = Φ c + Φ c' := by
    simp only [Φ, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have hΦsmul (a : ℤ_[p]) (c : ι → ℤ_[p]) : Φ (a • c) = a • Φ c := by
    simp only [Φ, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
  have hpn (n : ℕ) (z : M) : p ^ n • z = ((p : ℤ_[p]) ^ n) • z := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  have hstep (x : M) : ∃ c : ι → ℤ_[p], ∃ y, x = Φ c + p • y := by
    obtain ⟨y, hy⟩ := (hπ (x - s ⟨π x, x, rfl⟩)).1 (by rw [map_sub, hs, sub_self])
    refine ⟨Pi.single ⟨π x, x, rfl⟩ 1, y, ?_⟩
    simp only [Φ, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [hy, add_sub_cancel]
  choose v y hy using hstep
  -- `x = Σ_{k<J} p^k Φ(v xₖ) + p^J x_J` for `xₖ = y^[k] x`
  have hsum (x : M) (J : ℕ) : x = Φ (∑ k ∈ Finset.range J, (p : ℤ_[p]) ^ k • v (y^[k] x)) +
      p ^ J • y^[J] x := by
    induction J with
    | zero => simp [Φ]
    | succ J ih =>
      rw [Finset.sum_range_succ, hΦadd, hΦsmul, Function.iterate_succ_apply', pow_succ, mul_smul,
        add_assoc, ← hpn, ← smul_add, ← hy]
      exact ih
  refine ⟨⟨Finset.univ.image s, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  -- the limit of the coefficients
  have hlim (i : ι) : ∃ a : ℤ_[p], ∀ J, ∃ e, a = (∑ k ∈ Finset.range J,
      (p : ℤ_[p]) ^ k • v (y^[k] x)) i + (p : ℤ_[p]) ^ J * e :=
    exists_limit_padicInt _ fun J ↦ ⟨v (y^[J] x) i, by
      rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
  choose a ha using hlim
  have hx : x = Φ a := by
    rw [← sub_eq_zero]
    refine hsep _ fun J ↦ ?_
    choose e he using fun i ↦ ha i J
    have hae : a = (∑ k ∈ Finset.range J, (p : ℤ_[p]) ^ k • v (y^[k] x)) +
        (p : ℤ_[p]) ^ J • e := funext fun i ↦ by rw [he i]; rfl
    refine ⟨y^[J] x - Φ e, ?_⟩
    conv_rhs => rw [hsum x J, hae, hΦadd, hΦsmul]
    rw [smul_sub]
    simp only [hpn]
    abel
  rw [hx]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))

/-- **Rank of a rationalization.** Let `φ : M → V` be a `ℤ_p`-semilinear map to a
`ℚ_p`-vector space whose kernel is `p`-power torsion and whose image spans `V` up to powers of
`p`. Then `dim V = rank M`, since `V = M ⊗ ℚ_p`. -/
theorem finrank_eq_of_semilinear {M V : Type*} [AddCommGroup M] [Module ℤ_[p] M]
    [AddCommGroup V] [Module ℚ_[p] V] (φ : M →ₛₗ[algebraMap ℤ_[p] ℚ_[p]] V)
    (hker : ∀ m, φ m = 0 → ∃ a : ℕ, (p : ℤ_[p]) ^ a • m = 0)
    (hsurj : ∀ v, ∃ a : ℕ, (p : ℚ_[p]) ^ a • v ∈ Set.range φ) :
    finrank ℚ_[p] V = finrank ℤ_[p] M := by
  let : Module ℤ_[p] V := Module.compHom V (algebraMap ℤ_[p] ℚ_[p])
  have hsmul (a : ℤ_[p]) (v : V) : a • v = (a : ℚ_[p]) • v := rfl
  have : IsScalarTower ℤ_[p] ℚ_[p] V := ⟨fun a b v ↦ by
    rw [hsmul, Algebra.smul_def, mul_smul]; rfl⟩
  let f : M →ₗ[ℤ_[p]] V :=
    { toFun := φ
      map_add' := φ.map_add
      map_smul' := fun c m ↦ φ.map_smulₛₗ c m }
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hloc : IsLocalizedModule (Submonoid.powers (p : ℤ_[p])) f :=
    { map_units := fun x ↦ by
        obtain ⟨_, a, rfl⟩ := x
        rw [Module.End.isUnit_iff]
        have hu : ((p : ℤ_[p]) ^ a : ℚ_[p]) ≠ 0 := by
          rw [PadicInt.coe_natCast]
          exact pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
        refine ⟨fun v w h ↦ ?_, fun v ↦ ⟨((p : ℤ_[p]) ^ a : ℚ_[p])⁻¹ • v, ?_⟩⟩
        · exact smul_right_injective V hu h
        · change ((p : ℤ_[p]) ^ a : ℚ_[p]) • (((p : ℤ_[p]) ^ a : ℚ_[p])⁻¹ • v) = v
          rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
      surj := fun v ↦ by
        obtain ⟨a, m, hm⟩ := hsurj v
        refine ⟨⟨m, ⟨(p : ℤ_[p]) ^ a, a, rfl⟩⟩, ?_⟩
        change ((p : ℤ_[p]) ^ a : ℚ_[p]) • v = φ m
        rw [hm, PadicInt.coe_natCast]
      exists_of_eq := fun {m₁ m₂} h ↦ by
        obtain ⟨a, ha⟩ := hker (m₁ - m₂) (by rw [map_sub]; exact sub_eq_zero.2 h)
        refine ⟨⟨(p : ℤ_[p]) ^ a, a, rfl⟩, ?_⟩
        change (p : ℤ_[p]) ^ a • m₁ = (p : ℤ_[p]) ^ a • m₂
        rw [← sub_eq_zero, ← smul_sub, ha] }
  rw [IsFractionRing.finrank_right_eq ℤ_[p] ℚ_[p] V]
  exact IsLocalizedModule.finrank_eq (Submonoid.powers (p : ℤ_[p])) f
    (powers_le_nonZeroDivisors_of_noZeroDivisors hp0)

end Algebra

section Sequence

/-- The lattice `ℤ_p^d` as a representation over `ℤ`. -/
local notation "TZ" => TopRep.restrictScalarsInt.obj (intRep A)

private theorem coeffMap_smul_id_apply' (X : TopRep.{0} ℤ G) (N : ℤ) (n : ℕ)
    (c : continuousCohomology n X) : ContinuousCohomology.coeffMap (N • 𝟙 X) n c = N • c := by
  have h : ContinuousCohomology.coeffMap (N • 𝟙 X) n = N • 𝟙 _ := by
    have := Functor.Linear.map_smul (F := ContinuousCohomology.continuousCohomologyFunctor ℤ G n)
      (𝟙 X) N
    rw [CategoryTheory.Functor.map_id] at this
    exact this
  rw [h]
  rfl

private theorem coeffMap_coeffMap_apply' {X Y Z : TopRep.{0} ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : continuousCohomology n X) :
    ContinuousCohomology.coeffMap g n (ContinuousCohomology.coeffMap f n c) =
      ContinuousCohomology.coeffMap (f ≫ g) n c := by
  rw [ContinuousCohomology.coeffMap_comp]
  rfl

omit [IsTopologicalGroup G] in
private theorem projHom_pow_nsmul (n : ℕ) (x : Fin d → ℤ_[p]) : projHom A n (p ^ n • x) = 0 := by
  funext i
  change PadicInt.toZModPow n ((p ^ n • x) i) = 0
  rw [Pi.smul_apply, nsmul_eq_mul, map_mul, map_natCast, ZMod.natCast_self, zero_mul]

omit [IsTopologicalGroup G] in
private theorem pow_smul_comp_proj (n : ℕ) :
    (((p ^ n : ℕ) : ℤ) • 𝟙 TZ) ≫ proj A n = 0 := by
  ext x
  have hf : ((((p ^ n : ℕ) : ℤ) • 𝟙 TZ) : TZ ⟶ TZ).hom x = p ^ n • x := by
    change ((p ^ n : ℕ) : ℤ) • x = p ^ n • x
    exact natCast_zsmul _ _
  exact (congrArg (projHom A n) hf).trans (projHom_pow_nsmul A n x)

/-- The sequence `ℤ_p^d → ℤ_p^d → (ℤ/p^n)^d` of multiplication by `p^n` and reduction. -/
private abbrev powProj (n : ℕ) : ShortComplex (TopRep ℤ G) :=
  ShortComplex.mk (((p ^ n : ℕ) : ℤ) • 𝟙 TZ) (proj A n) (pow_smul_comp_proj A n)

omit [IsTopologicalGroup G] in
private theorem powProj_f_apply (n : ℕ) (x : TZ) : (powProj A n).f.hom x = p ^ n • x := by
  change ((p ^ n : ℕ) : ℤ) • x = p ^ n • x
  exact natCast_zsmul _ _

omit [IsTopologicalGroup G] in
private theorem powProj_isEmbedding (n : ℕ) : IsEmbedding (powProj A n).f.hom := by
  have : CompactSpace TZ := inferInstanceAs (CompactSpace (Fin d → ℤ_[p]))
  have : T2Space TZ := inferInstanceAs (T2Space (Fin d → ℤ_[p]))
  refine ((powProj A n).f.hom.continuous.isClosedEmbedding fun x y hxy ↦ ?_).isEmbedding
  have h' : (p ^ n • x : Fin d → ℤ_[p]) = p ^ n • y :=
    (powProj_f_apply A n x).symm.trans (hxy.trans (powProj_f_apply A n y))
  funext i
  have h : p ^ n • x i = p ^ n • y i := congrFun h' i
  rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at h
  exact mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) h

omit [IsTopologicalGroup G] in
private theorem powProj_exact (n : ℕ) :
    Function.Exact (powProj A n).f.hom (powProj A n).g.hom := by
  intro x
  constructor
  · intro hx
    have hi (i : Fin d) : ∃ c : ℤ_[p], (p : ℤ_[p]) ^ n * c = (x : Fin d → ℤ_[p]) i := by
      have h : PadicInt.toZModPow n ((x : Fin d → ℤ_[p]) i) = 0 := congrFun hx i
      rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton'] at h
      obtain ⟨c, hc⟩ := h
      exact ⟨c, by rw [mul_comm, hc]⟩
    choose c hc using hi
    refine ⟨(c : Fin d → ℤ_[p]), (powProj_f_apply A n _).trans ?_⟩
    show (p ^ n • c : Fin d → ℤ_[p]) = (x : Fin d → ℤ_[p])
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    exact hc i
  · rintro ⟨y, rfl⟩
    rw [powProj_f_apply]
    exact projHom_pow_nsmul A n y

omit [IsTopologicalGroup G] in
private theorem proj_surjective (n : ℕ) : Function.Surjective (proj A n).hom := fun v ↦ by
  refine ⟨(fun i ↦ (((v : Fin d → ZMod (p ^ n)) i).val : ℤ_[p]) : Fin d → ℤ_[p]), ?_⟩
  funext i
  change PadicInt.toZModPow n (((v : Fin d → ZMod (p ^ n)) i).val : ℤ_[p]) = _
  rw [map_natCast, ZMod.natCast_zmod_val]

private theorem exists_section_powProj (n : ℕ) :
    ∃ σ : C(G × (powProj A n).X₃.V, (powProj A n).X₂.V),
      (∀ h z, (powProj A n).g.hom (σ (h, z)) = z) ∧
      ∀ g h z, (powProj A n).X₂.ρ g (σ (h, z)) = σ (g * h, (powProj A n).X₃.ρ g z) := by
  have hsurj := proj_surjective A n
  have hY : Continuous fun q : G × levelRep A n ↦ (levelRep A n).ρ q.1 q.2 :=
    (isFiniteDiscreteRep_levelRep A n).continuous_action
  have hT : Continuous fun q : G × TZ ↦ (TZ).ρ q.1 q.2 := by
    change Continuous fun q : G × (Fin d → ℤ_[p]) ↦ A q.1 *ᵥ q.2
    exact (A.continuous.comp continuous_fst).matrix_mulVec continuous_snd
  let ρY : C(G × levelRep A n, levelRep A n) := ⟨fun q ↦ (levelRep A n).ρ q.1 q.2, hY⟩
  let ρT : C(G × TZ, TZ) := ⟨fun q ↦ (TZ).ρ q.1 q.2, hT⟩
  let inv : C(G × levelRep A n, G × levelRep A n) :=
    ⟨fun q ↦ (q.1⁻¹, q.2), continuous_fst.inv.prodMk continuous_snd⟩
  have : DiscreteTopology (levelRep A n) := (isFiniteDiscreteRep_levelRep A n).discrete
  let s : C(levelRep A n, TZ) := ⟨Function.surjInv hsurj, continuous_of_discreteTopology⟩
  let σ : C(G × levelRep A n, TZ) := ρT.comp (ContinuousMap.fst.prodMk (s.comp (ρY.comp inv)))
  have hσ (h : G) (z : levelRep A n) :
      σ (h, z) = (TZ).ρ h (Function.surjInv hsurj ((levelRep A n).ρ h⁻¹ z)) := rfl
  refine ⟨σ, fun h z ↦ ?_, fun g h z ↦ ?_⟩
  · change (proj A n).hom (σ (h, z)) = z
    rw [hσ, TopRep.hom_comm_apply, Function.surjInv_eq hsurj, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  · change (TZ).ρ g (σ (h, z)) = σ (g * h, (levelRep A n).ρ g z)
    rw [hσ, hσ, ← mul_apply_eq_comp ((levelRep A n).ρ (g * h)⁻¹), ← map_mul,
      _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, map_mul, mul_apply_eq_comp]

variable [LocallyCompactSpace G]

/-- **Exactness at `Hⁱ(G, ℤ_p^d)`.** A class whose reduction to `Hⁱ(G, (ℤ/p^n)^d)` vanishes is
divisible by `p^n`: the sequence `0 → ℤ_p^d → ℤ_p^d → (ℤ/p^n)^d → 0` has a continuous section, so
it gives a long exact sequence (`exists_coeffMap_eq_of_coeffMap_eq_zero_of_section`). -/
theorem exists_pow_nsmul_eq_of_reduceCohomology_eq_zero (n i : ℕ)
    (x : continuousCohomology i (intRep A)) (hx : reduceCohomology (proj A n) i x = 0) :
    ∃ y, p ^ n • y = x := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_powProj A n
  obtain ⟨y, hy⟩ := exists_coeffMap_eq_of_coeffMap_eq_zero_of_section (powProj A n)
    (powProj_isEmbedding A n) (powProj_exact A n) σ hσ hσ' _ hx
  refine ⟨restrictScalarsIntEquiv (intRep A) i y, ?_⟩
  rw [← map_nsmul, ← natCast_zsmul, ← coeffMap_smul_id_apply']
  change restrictScalarsIntEquiv (intRep A) i
    (ContinuousCohomology.coeffMap (powProj A n).f i y) = x
  rw [hy]
  exact AddEquiv.apply_symm_apply _ x

omit [LocallyCompactSpace G] in
/-- The reduction of `p^n Hⁱ(G, ℤ_p^d)` to `Hⁱ(G, (ℤ/p^n)^d)` vanishes. -/
theorem reduceCohomology_pow_nsmul (n i : ℕ) (y : continuousCohomology i (intRep A)) :
    reduceCohomology (proj A n) i (p ^ n • y) = 0 := by
  have h0 : ContinuousCohomology.coeffMap (0 : TZ ⟶ levelRep A n) i = 0 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ G i).map_zero _ _
  change ContinuousCohomology.coeffMap (proj A n) i
    ((restrictScalarsIntEquiv (intRep A) i).symm (p ^ n • y)) = 0
  rw [map_nsmul, ← natCast_zsmul, ← coeffMap_smul_id_apply', coeffMap_coeffMap_apply',
    pow_smul_comp_proj, h0]
  rfl

/-- **Exactness at `Hⁱ(G, (ℤ/p^n)^d)`.** There is a connecting map
`Hⁱ(G, (ℤ/p^n)^d) → Hⁱ⁺¹(G, ℤ_p^d)` whose kernel consists of reductions of classes of
`Hⁱ(G, ℤ_p^d)` (`exists_connecting_of_section`). -/
theorem exists_connecting_reduce (n i : ℕ) :
    ∃ δ : continuousCohomology i (levelRep A n) →+ continuousCohomology (i + 1) (intRep A),
      ∀ w, δ w = 0 → ∃ y, reduceCohomology (proj A n) i y = w := by
  obtain ⟨σ, hσ, hσ'⟩ := exists_section_powProj A n
  obtain ⟨δ, hδ⟩ := exists_connecting_of_section (powProj A n) (powProj_isEmbedding A n)
    (powProj_exact A n) σ hσ hσ' i
  refine ⟨(restrictScalarsIntEquiv (intRep A) (i + 1)).toAddMonoidHom.comp δ, fun w hw ↦ ?_⟩
  obtain ⟨y, hy⟩ := hδ w (by simpa using hw)
  exact ⟨restrictScalarsIntEquiv (intRep A) i y, by
    change ContinuousCohomology.coeffMap (proj A n) i ((restrictScalarsIntEquiv (intRep A) i).symm
      (restrictScalarsIntEquiv (intRep A) i y)) = w
    rw [AddEquiv.symm_apply_apply, ← hy]⟩

omit [LocallyCompactSpace G] in
/-- `Hⁱ(G, (ℤ/p^n)^d)` is killed by `p^n`. -/
theorem pow_nsmul_continuousCohomology_levelRep (n i : ℕ)
    (w : continuousCohomology i (levelRep A n)) : p ^ n • w = 0 := by
  have h0 : (((p ^ n : ℕ) : ℤ) • 𝟙 (levelRep A n)) = 0 := by
    ext v
    change ((p ^ n : ℕ) : ℤ) • v = 0
    funext j
    change (((p ^ n : ℕ) : ℤ) • (v : Fin d → ZMod (p ^ n)) j) = 0
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have h0' : ContinuousCohomology.coeffMap (0 : levelRep A n ⟶ levelRep A n) i = 0 :=
    (ContinuousCohomology.continuousCohomologyFunctor ℤ G i).map_zero _ _
  rw [← natCast_zsmul, ← coeffMap_smul_id_apply', h0, h0']
  rfl

end Sequence

section Limit

variable [CompactSpace G]

/-- Degree zero of `eq_zero_of_map_eq_zero_of_isInverseLimit`: a class of `H⁰(G, X)` vanishing in
all the `H⁰(G, Y_m)` is zero, since `X` embeds in the inverse limit of the `Y_m`. -/
theorem eq_zero_of_map_eq_zero_of_isInverseLimit_zero (X : TopRep.{0} ℤ G)
    (Y : ℕ → TopRep.{0} ℤ G) (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m)
    (t : ∀ m, Y (m + 1) ⟶ Y m) (ht : ∀ m, Function.Surjective (t m).hom)
    (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (z : continuousCohomology 0 X)
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) 0 z = 0) : z = 0 := by
  have hT := CohomologyLimit.isLimTower X Y hY π t ht hπ hX hXs
  have hd (K : CochainComplex (TopModuleCat.{0} ℤ) ℕ) (j : ℕ) (b : K.X j) :
      (K.d j 0).hom b = 0 := by
    rw [K.shape j 0 (by simp)]
    rfl
  obtain ⟨x, hx, rfl⟩ := CohomologyLimit.exists_cls _ 0 z
  have h0 : x = 0 := hT.inj 0 x 0 fun m ↦ by
    have h := hz m
    rw [show ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) 0 =
      HomologicalComplex.homologyMap
        (_root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (π m)) 0 from rfl,
      CohomologyLimit.homologyMap_cls, CohomologyLimit.cls_eq_zero_iff rfl] at h
    obtain ⟨b, hb⟩ := h
    rw [map_zero, ← hb, hd]
  subst h0
  exact (CohomologyLimit.cls_eq_zero_iff rfl hx).2 ⟨0, hd _ _ 0⟩

/-- **Detection at the finite levels**, in every degree: if the levels have finite cohomology,
a class of `Hⁱ(G, ℤ_p^d)` whose reductions to all levels vanish is zero (the inverse limit of
`ContinuousCohomologyLimit`). -/
theorem eq_zero_of_forall_reduceCohomology_eq_zero (i : ℕ)
    (hfin : ∀ j m, Finite (continuousCohomology j (levelRep A m)))
    (x : continuousCohomology i (intRep A))
    (hx : ∀ m, reduceCohomology (proj A m) i x = 0) : x = 0 := by
  apply (restrictScalarsIntEquiv (intRep A) i).symm.injective
  rw [map_zero]
  cases i with
  | zero =>
    exact eq_zero_of_map_eq_zero_of_isInverseLimit_zero _ (levelRep A)
      (isFiniteDiscreteRep_levelRep A) (proj A) (trans A) (trans_surjective A) (proj_trans A)
      (isEmbedding_proj A) (exists_proj_eq A) _ hx
  | succ j =>
    exact eq_zero_of_map_eq_zero_of_isInverseLimit _ (levelRep A)
      (isFiniteDiscreteRep_levelRep A) (proj A) (trans A) (trans_surjective A) (proj_trans A)
      (isEmbedding_proj A) (exists_proj_eq A) j (hfin j) _ hx

variable [LocallyCompactSpace G]

/-- **Finite generation.** If the levels have finite cohomology, `Hⁱ(G, ℤ_p^d)` is a finitely
generated `ℤ_p`-module: `Hⁱ(G, ℤ_p^d)/p` embeds in `Hⁱ(G, (ℤ/p)^d)`, and `Hⁱ(G, ℤ_p^d)` is
`p`-adically separated (`eq_zero_of_forall_reduceCohomology_eq_zero`). -/
theorem finite_continuousCohomology_intRep
    (hfin : ∀ j m, Finite (continuousCohomology j (levelRep A m))) (i : ℕ) :
    Module.Finite ℤ_[p] (continuousCohomology i (intRep A)) := by
  have := hfin i 1
  refine finite_of_separated (reduceCohomology (proj A 1) i) (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
    fun x hx ↦ ?_
  · obtain ⟨y, hy⟩ := exists_pow_nsmul_eq_of_reduceCohomology_eq_zero A 1 i x hx
    exact ⟨y, by simpa using hy⟩
  · rintro ⟨y, rfl⟩
    simpa using reduceCohomology_pow_nsmul A 1 i y
  · refine eq_zero_of_forall_reduceCohomology_eq_zero A i hfin x fun m ↦ ?_
    obtain ⟨y, rfl⟩ := hx m
    exact reduceCohomology_pow_nsmul A m i y

/-- **The orders of the levels.** If the levels have finite cohomology, then
`p^{n r} ≤ #Hⁱ(G, (ℤ/p^n)^d) ≤ C p^{n r}` for `r` the rank of `Hⁱ(G, ℤ_p^d)` and `C` independent
of `n`: `Hⁱ(G, ℤ_p^d)/p^n` embeds in `Hⁱ(G, (ℤ/p^n)^d)` with cokernel inside the torsion of
`Hⁱ⁺¹(G, ℤ_p^d)`, which is finite (J. Tate, *Relations between `K₂` and Galois cohomology*,
Invent. Math. 36 (1976), 257–274, §2). -/
theorem exists_card_continuousCohomology_levelRep_le
    (hfin : ∀ j m, Finite (continuousCohomology j (levelRep A m))) (i : ℕ) :
    ∃ C : ℕ, ∀ n, p ^ (n * finrank ℤ_[p] (continuousCohomology i (intRep A))) ≤
        Nat.card (continuousCohomology i (levelRep A n)) ∧
      Nat.card (continuousCohomology i (levelRep A n)) ≤
        C * p ^ (n * finrank ℤ_[p] (continuousCohomology i (intRep A))) := by
  have := finite_continuousCohomology_intRep A hfin i
  have := finite_continuousCohomology_intRep A hfin (i + 1)
  obtain ⟨C, hC⟩ := exists_card_range_le_of_ker_eq_pow_nsmul (p := p)
    (continuousCohomology i (intRep A))
  let Tor := Submodule.torsion ℤ_[p] (continuousCohomology (i + 1) (intRep A))
  have : Finite Tor := finite_torsion_padicInt _
  refine ⟨C * Nat.card Tor, fun n ↦ ?_⟩
  have := hfin i n
  let π := reduceCohomology (proj A n) i
  obtain ⟨-, hlow, hup⟩ := hC n π fun x ↦
    ⟨exists_pow_nsmul_eq_of_reduceCohomology_eq_zero A n i x, by
      rintro ⟨y, rfl⟩
      exact reduceCohomology_pow_nsmul A n i y⟩
  obtain ⟨δ, hδ⟩ := exists_connecting_reduce A n i
  have hp0 : ((p : ℤ_[p]) ^ n) ∈ nonZeroDivisors ℤ_[p] := mem_nonZeroDivisors_of_ne_zero
    (pow_ne_zero n (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have hδt (w : continuousCohomology i (levelRep A n)) : δ w ∈ Tor.toAddSubgroup := by
    refine Submodule.mem_torsion_iff _ |>.2 ⟨⟨_, hp0⟩, ?_⟩
    change ((p : ℤ_[p]) ^ n) • δ w = 0
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      pow_nsmul_continuousCohomology_levelRep A n i w, map_zero]
  let δ' := δ.codRestrict Tor.toAddSubgroup hδt
  have h1 : Nat.card (continuousCohomology i (levelRep A n)) ≤ Nat.card π.range * Nat.card Tor :=
    natCard_le_natCard_mul_of_ker_le (Y := Tor.toAddSubgroup) π.range δ' fun w hw ↦
      hδ w (congrArg Subtype.val hw)
  have h2 : Nat.card π.range ≤ Nat.card (continuousCohomology i (levelRep A n)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  refine ⟨hlow.trans h2, h1.trans ?_⟩
  calc Nat.card π.range * Nat.card Tor ≤ C * p ^ _ * Nat.card Tor := Nat.mul_le_mul_right _ hup
    _ = _ := by ring

end Limit

section Rational

variable [CompactSpace G] {W : TopRep ℚ_[p] G} [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
  (b : Module.Basis (Fin d) ℚ_[p] W.V) (hb : ∀ g i j, ‖mat b g i j‖ ≤ 1)
  (hc : Continuous fun x : G × W.V ↦ W.ρ x.1 x.2)

/-- **Rationalization of ranks.** For the lattice spanned by a basis `b` of `W` in which `G`
acts by integral matrices, `dim Hⁱ(G, W)` is the rank of `Hⁱ(G, ℤ_p^d)`: the specialization
`Hⁱ(G, ℤ_p^d) → Hⁱ(G, W)` has `p`-power torsion kernel and spans up to powers of `p`
(`CohomologyRationalization`), so `Hⁱ(G, W) = Hⁱ(G, ℤ_p^d) ⊗ ℚ_p`. -/
theorem finrank_continuousCohomology_eq_finrank_intRep (i : ℕ) :
    finrank ℚ_[p] (continuousCohomology i W) =
      finrank ℤ_[p] (continuousCohomology i (intRep (intMat b hb hc))) :=
  finrank_eq_of_semilinear
    (cohomologySpecialization (latticeMap b hb hc) (latticeMap_equivariant b hb hc) i)
    (fun m hm ↦ exists_pow_smul_eq_zero_of_cohomologySpecialization_eq_zero (latticeMap b hb hc)
      (latticeMap_equivariant b hb hc) (isOpenEmbedding_latticeMap b hb hc)
      (exists_pow_smul_mem_range_latticeMap b hb hc) i m hm)
    fun v ↦ by
      obtain ⟨a, x, hx⟩ := exists_pow_smul_eq_cohomologySpecialization (latticeMap b hb hc)
        (latticeMap_equivariant b hb hc) (isOpenEmbedding_latticeMap b hb hc)
        (exists_pow_smul_mem_range_latticeMap b hb hc) i v
      exact ⟨a, x, hx.symm⟩

end Rational

end SectionConjecture.Standard.LatticeLevels
