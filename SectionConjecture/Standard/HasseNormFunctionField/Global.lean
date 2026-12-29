import SectionConjecture.Standard.HasseNormFunctionField.ConstantNorm
import SectionConjecture.Standard.HasseNormFunctionField.ConstantSplitting
import SectionConjecture.Standard.HasseNormFunctionField.LocalClosure

/-!
# From local to global splittings over an exact field of constants

Let `K` be a function field with exact finite field of constants `k` and `f` a factor set of a
finite Galois extension `L/K` that splits on the decomposition groups of all nontrivial valuation
subrings of an algebraic closure. By Tsen's theorem `f` splits over a finite constant extension
`F/K`. So, after inflation to `F L`, it is cohomologous to the factor set of a scalar `a ∈ Kˣ` for
the cyclic extension `F/K`. The local splittings show that `a` satisfies the hypothesis of the
norm theorem for constant extensions, so `a` is a norm and the inflation of `f` splits. As
inflation is injective, `f` splits.
-/

set_option autoImplicit false

namespace SectionConjecture.Standard.HasseNorm

open TauCeti _root_.ValuationSubring

section Layers

variable {K Λ : Type} [Field K] [Field Λ] [Algebra K Λ]

/-- Restriction to a normal subextension in two steps. -/
theorem restrictNormal_restrictNormal (E M : IntermediateField K Λ) [Normal K E] [Normal K M]
    [Algebra E M] [IsScalarTower K E M] [IsScalarTower E M Λ] (G : Gal(Λ/K)) :
    (G.restrictNormal M).restrictNormal E = G.restrictNormal E := by
  ext x
  have h1 := congrArg (algebraMap M Λ) (AlgEquiv.restrictNormal_commutes (G.restrictNormal M) E x)
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.restrictNormal_commutes G M,
    ← IsScalarTower.algebraMap_apply] at h1
  exact h1.trans (AlgEquiv.restrictNormal_commutes G E x).symm

/-- Restriction to a normal subextension is multiplicative. -/
theorem restrictNormal_mul (E : IntermediateField K Λ) [Normal K E] (G H : Gal(Λ/K)) :
    (G * H).restrictNormal E = G.restrictNormal E * H.restrictNormal E :=
  map_mul (AlgEquiv.restrictNormalHom E) G H

variable (F L M : IntermediateField K Λ) [FiniteDimensional K F] [IsGalois K F]
  [FiniteDimensional K L] [IsGalois K L] [FiniteDimensional K M] [IsGalois K M]
  [Algebra F M] [Algebra L M] [IsScalarTower K F M] [IsScalarTower K L M]
  [IsScalarTower F M Λ] [IsScalarTower L M Λ]

omit [FiniteDimensional K F] [IsGalois K F] [FiniteDimensional K L] [FiniteDimensional K M] in
/-- A splitting over `F` with values in `M` splits the restriction to `F` of the inflation to
`M`. -/
theorem FactorSet.SplitBy.restrict_splits [Normal K Λ] {f : FactorSet K L} {b : Gal(L/K) → Λ}
    (hb : f.SplitBy F.fixingSubgroup b) (hbM : ∀ g, b g ∈ M) :
    ((f.inflate M).restrict F).Splits := by
  have hlift : ∀ σ : Gal(M/F), ∃ G ∈ F.fixingSubgroup,
      G.restrictNormal M = σ.restrictScalars K := fun σ => by
    obtain ⟨G, hG⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := M) Λ
      (σ.restrictScalars K)
    refine ⟨G, (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx => ?_, hG⟩
    have h1 := AlgEquiv.restrictNormal_commutes G M (algebraMap F M ⟨x, hx⟩)
    have h2 : G.restrictNormal M (algebraMap F M ⟨x, hx⟩) = algebraMap F M ⟨x, hx⟩ :=
      (DFunLike.congr_fun hG _).trans (σ.commutes _)
    rw [h2, ← IsScalarTower.algebraMap_apply] at h1
    exact h1.symm
  choose l hl hlM using hlift
  have hlL : ∀ σ, (σ.restrictScalars K).restrictNormal L = (l σ).restrictNormal L := fun σ => by
    rw [← restrictNormal_restrictNormal L M, hlM]
  let b' : Gal(L/K) → M := fun g => ⟨b g, hbM g⟩
  have hb' : ∀ g, algebraMap M Λ (b' g) = b g := fun _ => rfl
  refine ⟨fun σ => b' ((σ.restrictScalars K).restrictNormal L),
    fun σ h0 => hb.1 _ (congrArg Subtype.val h0), fun σ τ => ?_⟩
  apply (algebraMap M Λ).injective
  have h2 : ∀ x : M, algebraMap M Λ (σ x) = l σ (algebraMap M Λ x) := fun x => by
    rw [← AlgEquiv.restrictNormal_commutes, hlM]
    rfl
  have h3 : ((σ * τ).restrictScalars K).restrictNormal L = (l σ * l τ).restrictNormal L := by
    rw [restrictNormal_mul, ← hlL, ← hlL]
    exact map_mul (AlgEquiv.restrictNormalHom L) (σ.restrictScalars K) (τ.restrictScalars K)
  have h4 : algebraMap M Λ (((f.inflate M).restrict F).val σ τ) =
      algebraMap L Λ (f.val ((l σ).restrictNormal L) ((l τ).restrictNormal L)) := by
    rw [← hlL, ← hlL]
    exact (IsScalarTower.algebraMap_apply L M Λ _).symm
  rw [map_mul, map_mul, h2, hb', hb', hb', h3, h4, hlL, hlL]
  exact hb.2 (l σ) (hl σ) (l τ) (hl τ)

omit [FiniteDimensional K F] [FiniteDimensional K L] [FiniteDimensional K M] in
/-- If `c` compares the inflations to `M` of `f` and of the factor set of the scalar `a`, then the
quotient of a splitting of `f` on `D` by `c` is a splitting of the factor set of `a` on `D`. -/
theorem FactorSet.SplitBy.div_cochain {f : FactorSet K L} {D : Subgroup Gal(Λ/K)}
    {β : Gal(L/K) → Λ} (hβ : f.SplitBy D β) (u : Numbering Gal(F/K)) (a : Kˣ)
    (c : Gal(M/K) → M) (hc : ∀ g, c g ≠ 0)
    (hcf : ∀ g h, c g * g (c h) * ((u.factor (L := F) a.ne_zero).inflate M).val g h =
      (f.inflate M).val g h * c (g * h)) :
    ∀ G ∈ D, ∀ H ∈ D,
      β (G.restrictNormal L) / algebraMap M Λ (c (G.restrictNormal M)) *
          G (β (H.restrictNormal L) / algebraMap M Λ (c (H.restrictNormal M))) =
        algebraMap K Λ a ^ u.carry (G.restrictNormal F) (H.restrictNormal F) *
          (β ((G * H).restrictNormal L) / algebraMap M Λ (c ((G * H).restrictNormal M))) := by
  intro G hG H hH
  have hcΛ : ∀ g, algebraMap M Λ (c g) ≠ 0 := fun g => (map_ne_zero _).mpr (hc g)
  have h1 := hβ.2 G hG H hH
  have h2 := congrArg (algebraMap M Λ) (hcf (G.restrictNormal M) (H.restrictNormal M))
  have h3 : algebraMap M Λ (((u.factor (L := F) a.ne_zero).inflate M).val
      (G.restrictNormal M) (H.restrictNormal M)) =
      algebraMap K Λ a ^ u.carry (G.restrictNormal F) (H.restrictNormal F) := by
    rw [← restrictNormal_restrictNormal F M G, ← restrictNormal_restrictNormal F M H]
    change algebraMap M Λ (algebraMap F M (algebraMap K F a ^ _)) = _
    rw [← IsScalarTower.algebraMap_apply, map_pow, ← IsScalarTower.algebraMap_apply]
  have h4 : algebraMap M Λ ((f.inflate M).val (G.restrictNormal M) (H.restrictNormal M)) =
      (f.val (G.restrictNormal L) (H.restrictNormal L) : Λ) := by
    rw [← restrictNormal_restrictNormal L M G, ← restrictNormal_restrictNormal L M H]
    exact (IsScalarTower.algebraMap_apply L M Λ _).symm
  rw [map_mul, map_mul, map_mul, h3, h4, AlgEquiv.restrictNormal_commutes,
    ← restrictNormal_mul] at h2
  have h5 := hcΛ (G.restrictNormal M)
  have h6 := (map_ne_zero G).mpr (hcΛ (H.restrictNormal M))
  have h7 := hcΛ ((G * H).restrictNormal M)
  rw [map_div₀, div_mul_div_comm, h1, mul_div_assoc', div_eq_div_iff (mul_ne_zero h5 h6) h7]
  linear_combination -β ((G * H).restrictNormal L) * h2

end Layers

/-- **Local splittings give a global splitting**, over an exact finite field of constants. -/
theorem FactorSet.splits_of_local_of_isIntegrallyClosedIn {k K Λ : Type} [Field k] [Finite k]
    [Field K] [Field Λ] [Algebra k K] [Algebra k Λ] [Algebra K Λ] [IsScalarTower k K Λ]
    [IsAlgClosure K Λ] (hK : IsFunctionField k K) (hex : IsIntegrallyClosedIn k K)
    (L : IntermediateField K Λ) [FiniteDimensional K L] [IsGalois K L] (f : FactorSet K L)
    (h : ∀ w : ValuationSubring Λ, w ≠ ⊤ →
      ∃ b, f.SplitBy (decompositionSubgroup K w) b ∧ ∀ g, IsSeparable K (b g)) :
    f.Splits := by
  classical
  have : IsAlgClosed Λ := IsAlgClosure.isAlgClosed K
  have : Algebra.IsAlgebraic K Λ := IsAlgClosure.isAlgebraic
  have : Normal K Λ := normal_iff.mpr fun x =>
    ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  -- a finite constant extension over which `f` splits
  obtain ⟨k', b, _, hb, hbF⟩ := exists_splitBy_constantCompositum L hK f
  have : Finite k' := Module.finite_of_finite k
  let F := constantCompositum K k' Λ
  let : Algebra k' F := algebraCompositum k' K Λ
  have : IsScalarTower k k' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcomp : constantCompositum K k' F = ⊤ := constantCompositum_self k' K Λ
  have : FiniteDimensional K F := finiteDimensional_of_constantCompositum_eq_top (k := k) hcomp
  have : IsGalois K F := isGalois_of_constantCompositum k hcomp
  let ρ : Gal(F/K) →* Gal(k'/k) :=
    (AlgEquiv.restrictNormalHom k').comp (AlgEquiv.restrictScalarsHom k)
  have hρ : Function.Injective ρ := by
    rw [injective_iff_map_eq_one]
    intro σ hσ
    refine eq_one_of_constants hcomp σ fun c => ?_
    have h1 := AlgEquiv.restrictNormal_commutes (σ.restrictScalars k) k' c
    have h2 : (σ.restrictScalars k).restrictNormal k' = 1 := hσ
    rw [h2] at h1
    exact h1.symm
  have : IsCyclic Gal(F/K) := isCyclic_of_injective ρ hρ
  obtain ⟨u⟩ := Numbering.exists_of_cyclic (G := Gal(F/K))
  -- the inflation to `M = F L`
  let M := F ⊔ L
  let : Algebra F M := (IntermediateField.inclusion (le_sup_left : F ≤ M)).toRingHom.toAlgebra
  let : Algebra L M := (IntermediateField.inclusion (le_sup_right : L ≤ M)).toRingHom.toAlgebra
  have : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional K M := inferInstance
  have : Algebra.IsSeparable K M := by
    rw [← le_separableClosure_iff]
    exact sup_le (le_separableClosure K Λ F) (le_separableClosure K Λ L)
  have : IsGalois K M := ⟨⟩
  have : IsScalarTower F M Λ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L M Λ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hres : ((f.inflate M).restrict F).Splits := hb.restrict_splits F L M hbF
  -- it is the factor set of a scalar
  obtain ⟨e, he⟩ := exists_inflate_cls_eq (L := F) (f.inflate M) hres
  obtain ⟨a, ha⟩ := u.exists_factor_cls_eq e
  have hae : ((u.factor (L := F) a.ne_zero).inflate M).cls = (f.inflate M).cls := by
    rw [← he, ← map_cls_inflate, ← map_cls_inflate, ha]
  -- the scalar is a norm
  have hnorm : ∃ z : F, Algebra.norm K z = a := by
    obtain ⟨c, hc, hcf⟩ := (cls_eq_iff _ _).mp hae.symm
    refine exists_norm_eq_of_relativeDegree_dvd hK hex hcomp a fun P => ?_
    obtain ⟨w, hw⟩ := exists_comap_eq (Λ := Λ) P.integers
    have hwt : w ≠ ⊤ := by
      rintro rfl
      refine P.integers_ne_top (hw.symm.trans ?_)
      exact ValuationSubring.ext _ _ fun x => iff_of_true trivial trivial
    obtain ⟨β, hβ, hβs⟩ := h w hwt
    refine relativeDegree_dvd_ord_of_decompositionSubgroup hK F M hcomp u a P w hw
      (fun G => β (G.restrictNormal L) / algebraMap M Λ (c (G.restrictNormal M)))
      (fun G => div_ne_zero (hβ.1 _) ((map_ne_zero _).mpr (hc _))) (fun G => ?_)
      (fun G H hGH => ?_) (hβ.div_cochain F L M u a c hc hcf)
    · rw [← mem_separableClosure_iff]
      exact div_mem (mem_separableClosure_iff.mpr (hβs _))
        (le_separableClosure K Λ M (c (G.restrictNormal M)).2)
    · rw [← restrictNormal_restrictNormal L M G, ← restrictNormal_restrictNormal L M H, hGH]
  refine f.splits_of_inflate (M := M) ?_
  rw [← cls_eq_zero_iff, ← hae, ← map_cls_inflate,
    (cls_eq_zero_iff _).mpr (u.factor_splits a hnorm), map_zero]

end SectionConjecture.Standard.HasseNorm
