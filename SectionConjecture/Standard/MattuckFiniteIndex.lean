import SectionConjecture.Standard.MattuckOpenSubgroup
import SectionConjecture.PartI.LocalPointDivision
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A group with a subgroup of finite index isomorphic to `ℤ_p^d`

An abelian group `M` with a subgroup `U` of finite index isomorphic to `ℤ_p^d` is isomorphic to
`F × ℤ_p^d` with `F` finite (`exists_addEquiv_finite_prod_of_finiteIndex`). This is the algebraic
step from the analytic form of Mattuck's theorem to its usual form
(`exists_addEquiv_point_finite_prod_padicInt`, `Standard/MattuckRank.lean`). For `L` finite over
`ℚ_p`, the open subgroup of `A(L)` given by the formal group logarithm
(`exists_isOpen_addSubgroup_addEquiv_padicInt`) has finite index since `A(L)` is compact
(`exists_finiteIndex_addSubgroup_addEquiv_padicInt`).

With `m` the index, `θ(x) = m x ∈ U ≅ ℤ_p^d` is additive with finite kernel, the torsion of `M`.
Its image `W` is a `ℤ_p`-submodule of `ℤ_p^d` containing `m ℤ_p^d`, so free of rank `d`. The
surjection `M → W` splits: write `m = p^a b` with `p ∤ b`; each basis vector of `W` lifts to some
`x` with `p^a x = u ∈ U`, and `n + p^a c ↦ n x + c u` (with `c u` computed in `U ≅ ℤ_p^d`) is a
well-defined additive map `ℤ_p → M` (`exists_addMonoidHom_padicInt`).
-/

open SAV Module

namespace SectionConjecture.Standard

noncomputable section

section Glue

variable {p : ℕ} [Fact p.Prime]

/-- Every `c ∈ ℤ_p` is `n + p^a c'` with `n ∈ ℤ` and `c' ∈ ℤ_p`. -/
theorem exists_eq_intCast_add_pow_mul (a : ℕ) (c : ℤ_[p]) :
    ∃ (n : ℤ) (c' : ℤ_[p]), c = n + p ^ a * c' := by
  obtain ⟨c', hc'⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec a c)
  exact ⟨(c.appr a : ℕ), c', by push_cast; rw [mul_comm, hc']; ring⟩

/-- If `p^a x = j(z)` for an additive map `j` from a `ℤ_p`-module, then `n + p^a c ↦ n x + j(c z)`
is a well-defined additive map `f : ℤ_p → M`, and `p^a f(c) = j(c z)`. It is well defined since
`n + p^a c = 0` forces `p^a ∣ n` in `ℤ`. -/
theorem exists_addMonoidHom_padicInt {M V : Type*} [AddCommGroup M] [AddCommGroup V]
    [Module ℤ_[p] V] (j : V →+ M) (a : ℕ) (x : M) (z : V) (hx : p ^ a • x = j z) :
    ∃ f : ℤ_[p] →+ M, ∀ c, p ^ a • f c = j (c • z) := by
  let π : ℤ × ℤ_[p] →+ ℤ_[p] :=
    (Int.castAddHom ℤ_[p]).coprod (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ a))
  have hπ (q : ℤ × ℤ_[p]) : π q = q.1 + p ^ a * q.2 := rfl
  have hsurj : Function.Surjective π := fun c ↦ by
    obtain ⟨n, c', rfl⟩ := exists_eq_intCast_add_pow_mul a c
    exact ⟨(n, c'), rfl⟩
  let g : ℤ × ℤ_[p] →+ M :=
    (zmultiplesHom M x).coprod (j.comp (LinearMap.toSpanSingleton ℤ_[p] V z).toAddMonoidHom)
  have hg (q : ℤ × ℤ_[p]) : g q = q.1 • x + j (q.2 • z) := rfl
  have hker : π.ker ≤ g.ker := by
    rintro ⟨n, c'⟩ hq
    rw [AddMonoidHom.mem_ker, hπ] at hq
    have hn : ((n : ℤ) : ZMod (p ^ a)) = 0 := by
      have := congrArg (PadicInt.toZModPow a) hq
      rwa [map_add, map_mul, map_pow, map_intCast, map_natCast, ← Nat.cast_pow,
        ZMod.natCast_self, zero_mul, add_zero, map_zero] at this
    obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd n (p ^ a)).1 hn
    have hc : c' = -k := by
      have hp : ((p : ℤ_[p]) ^ a) ≠ 0 :=
        pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
      refine mul_left_cancel₀ hp ?_
      push_cast at hq
      linear_combination hq
    rw [AddMonoidHom.mem_ker, hg, hc]
    simp only [neg_smul, Int.cast_smul_eq_zsmul, map_neg, map_zsmul, ← hx]
    rw [mul_comm, mul_zsmul, natCast_zsmul, add_neg_cancel]
  let f := π.liftOfRightInverse (Function.surjInv hsurj) (Function.rightInverse_surjInv hsurj)
    ⟨g, hker⟩
  have hf (q : ℤ × ℤ_[p]) : f (π q) = g q :=
    π.liftOfRightInverse_comp_apply _ _ ⟨g, hker⟩ q
  refine ⟨f, fun c ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hsurj c
  rw [hf, hg, hπ, smul_add, smul_comm, hx, ← map_zsmul, ← map_nsmul, ← map_add, add_smul,
    Int.cast_smul_eq_zsmul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- An abelian group with a subgroup of finite index isomorphic to `ℤ_p^d` is isomorphic to
`F × ℤ_p^d` with `F` finite. -/
theorem exists_addEquiv_finite_prod_of_finiteIndex {M : Type} [AddCommGroup M] (U : AddSubgroup M)
    [U.FiniteIndex] {d : ℕ} (e : U ≃+ (Fin d → ℤ_[p])) :
    ∃ (F : Type) (_ : AddCommGroup F), Finite F ∧ Nonempty (M ≃+ F × (Fin d → ℤ_[p])) := by
  classical
  set m := U.index
  have hm : m ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hmU (x : M) : m • x ∈ U := U.nsmul_index_mem x
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  have hbu : IsUnit (b : ℤ_[p]) := PadicInt.isUnit_iff.2
    (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hb))
  let j : (Fin d → ℤ_[p]) →+ M := U.subtype.comp e.symm.toAddMonoidHom
  let θ : M →+ (Fin d → ℤ_[p]) :=
    { toFun := fun x ↦ e ⟨m • x, hmU x⟩
      map_zero' := by simp only [smul_zero]; exact e.map_zero
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        exact Subtype.ext (smul_add m x y) }
  have hθ (x : M) : θ x = e ⟨m • x, hmU x⟩ := rfl
  have hθj (v : Fin d → ℤ_[p]) : θ (j v) = m • v := by
    rw [hθ, ← e.apply_symm_apply (m • v), map_nsmul]
    rfl
  have hθb (y : M) (z : Fin d → ℤ_[p]) (hy : p ^ a • y = j z) : θ y = b • z := by
    rw [hθ, ← e.apply_symm_apply (b • z), map_nsmul]
    congr 1
    refine Subtype.ext ?_
    change m • y = b • (e.symm z : M)
    rw [show m = b * p ^ a by rw [hab, mul_comm], mul_smul, hy]
    rfl
  -- the image of `θ` is a `ℤ_p`-submodule
  let W : Submodule ℤ_[p] (Fin d → ℤ_[p]) :=
    { carrier := Set.range θ
      add_mem' := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
        exact ⟨x + y, map_add θ x y⟩
      zero_mem' := ⟨0, map_zero θ⟩
      smul_mem' := by
        rintro c _ ⟨x, rfl⟩
        obtain ⟨n, c', rfl⟩ := exists_eq_intCast_add_pow_mul a c
        refine ⟨n • x + j ((c' * ↑hbu.unit⁻¹) • θ x), ?_⟩
        rw [map_add, map_zsmul, hθj, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, add_smul,
          Int.cast_smul_eq_zsmul]
        congr 2
        rw [hab]
        push_cast
        linear_combination ((p : ℤ_[p]) ^ a * c') * hbu.mul_val_inv }
  have hW (x : M) : θ x ∈ W := ⟨x, rfl⟩
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ_[p] (Fin d)) W
  have : Module.Finite ℤ_[p] W := Module.Finite.of_basis B
  -- `W` has rank `d`: it contains `m ℤ_p^d`
  have hn : n = d := by
    refine le_antisymm ?_ ?_
    · have h := Submodule.finrank_le W
      rwa [Module.finrank_eq_card_basis B, Fintype.card_fin, Module.finrank_fin_fun] at h
    · let ι : (Fin d → ℤ_[p]) →ₗ[ℤ_[p]] W :=
        { toFun := fun v ↦ ⟨m • v, hθj v ▸ hW (j v)⟩
          map_add' := fun v w ↦ Subtype.ext (smul_add m v w)
          map_smul' := fun c v ↦ Subtype.ext (smul_comm m c v) }
      have hι : Function.Injective ι := fun v w h ↦
        smul_right_injective (Fin d → ℤ_[p]) hm (congrArg Subtype.val h)
      have := LinearMap.finrank_le_finrank_of_injective hι
      rwa [Module.finrank_fin_fun, B.equivFun.finrank_eq, Module.finrank_fin_fun] at this
  subst hn
  -- a section of `θ` over `W`, from lifts `x_i` with `p ^ a • x_i ∈ U`
  have hlift (i : Fin n) : ∃ f : ℤ_[p] →+ M, ∀ c, θ (f c) = c • (B i : Fin n → ℤ_[p]) := by
    obtain ⟨y, hy⟩ := W.smul_mem (↑hbu.unit⁻¹ : ℤ_[p]) (B i).2
    have hx : p ^ a • (b • y) ∈ U := by
      rw [smul_smul, ← hab]
      exact hmU y
    obtain ⟨f, hf⟩ := exists_addMonoidHom_padicInt (p := p) j a (b • y) (e ⟨_, hx⟩)
      (by simp [j])
    refine ⟨f, fun c ↦ ?_⟩
    have h1 := hθb _ _ (hf c)
    have h2 : θ (b • y) = b • e ⟨_, hx⟩ := hθb _ _ (by simp [j])
    rw [map_nsmul, hy, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_smul, hbu.mul_val_inv, one_smul]
      at h2
    rw [h1, h2, smul_comm]
  choose f hf using hlift
  let s : W →+ M := ∑ i, (f i).comp (B.coord i).toAddMonoidHom
  have hs (w : W) : θ (s w) = w := by
    simp only [s, AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, map_sum, hf]
    have h := congrArg Subtype.val (B.sum_repr w)
    rw [Submodule.coe_sum] at h
    simpa using h
  let θW : M →+ W := AddMonoidHom.codRestrict θ W.toAddSubgroup hW
  have hθW (x : M) : (θW x : Fin n → ℤ_[p]) = θ x := rfl
  have hsθ (w : W) : θW (s w) = w := Subtype.ext (hs w)
  -- the finite factor is the kernel of `θ`
  have hker (x : M) (hxU : x ∈ U) (hx : θ x = 0) : x = 0 := by
    have : j (e ⟨x, hxU⟩) = x := by simp [j]
    rw [← this, hθj] at hx
    rw [← this, smul_eq_zero.1 hx |>.resolve_left hm, map_zero]
  have hfin : Finite θ.ker := by
    refine Finite.of_injective (fun x : θ.ker ↦ (x : M ⧸ U)) fun x y hxy ↦ ?_
    rw [QuotientAddGroup.eq] at hxy
    have h : -(x : M) + y = 0 := hker _ hxy (by
      rw [map_add, map_neg, AddMonoidHom.mem_ker.1 x.2, AddMonoidHom.mem_ker.1 y.2, neg_zero,
        add_zero])
    exact Subtype.ext (neg_add_eq_zero.1 h)
  let Φ : M ≃+ θ.ker × W :=
    { toFun := fun x ↦ (⟨x - s (θW x), by rw [AddMonoidHom.mem_ker, map_sub, hs, hθW, sub_self]⟩,
        θW x)
      invFun := fun q ↦ q.1 + s q.2
      left_inv := fun x ↦ sub_add_cancel x _
      right_inv := fun q ↦ by
        have h : θW (q.1 + s q.2) = q.2 := by
          rw [map_add, hsθ]
          have : θW q.1 = 0 := Subtype.ext q.1.2
          rw [this, zero_add]
        ext1
        · exact Subtype.ext (by simp only [h, add_sub_cancel_right])
        · exact h
      map_add' := fun x y ↦ by
        ext1
        · refine Subtype.ext ?_
          simp only [map_add, AddSubgroup.coe_add, Prod.fst_add]
          abel
        · simp only [map_add, Prod.snd_add] }
  exact ⟨θ.ker, inferInstance, hfin, ⟨Φ.trans ((AddEquiv.refl _).prodCongr B.equivFun.toAddEquiv)⟩⟩

end Glue

/-- For `L` finite over `ℚ_p`, `A(L)` has a subgroup of finite index isomorphic to
`ℤ_p^{g [L : ℚ_p]}`: the open subgroup of `exists_isOpen_addSubgroup_addEquiv_padicInt`, for the
spectral norm on `L`, has finite index since `A(L)` is compact (`compactSpace_chartTopology`). -/
theorem exists_finiteIndex_addSubgroup_addEquiv_padicInt (p : ℕ) [Fact p.Prime] {k : Type}
    [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L] [Algebra ℚ_[p] L]
    [FiniteDimensional ℚ_[p] L] :
    ∃ U : AddSubgroup (A.Point L), U.FiniteIndex ∧
      Nonempty (U ≃+ (Fin (A.dimNat * finrank ℚ_[p] L) → ℤ_[p])) := by
  let := spectralNorm.normedField ℚ_[p] L
  let := spectralNorm.normedAlgebra ℚ_[p] L
  have : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  have : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let := AV.Local.pointTopology A L
  have := AV.Local.isTopologicalAddGroup_pointTopology A L
  have : CompactSpace (A.Point L) :=
    AV.Local.compactSpace_chartTopology (AV.Local.adjoin_pointGens A)
  obtain ⟨U, hU, he⟩ := exists_isOpen_addSubgroup_addEquiv_padicInt p A L
  have := AddSubgroup.quotient_finite_of_isOpen U hU
  exact ⟨U, AddSubgroup.finiteIndex_of_finite_quotient, he⟩

end

end SectionConjecture.Standard
