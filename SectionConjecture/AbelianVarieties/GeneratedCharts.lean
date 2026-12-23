import SectionConjecture.AbelianVarieties.NeronTate
import SectionConjecture.Standard.WeilHeight
import OAI.NumberTheory.Transcendence.Geo.Proj.Vector
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper

/-!
# Affine charts cut out by generating sections

Let `t` be a finite family of sections generating a line bundle on an abelian variety `A`
over a field `k`, such that the associated morphism `A → ℙ_k` is a closed immersion. Each
unit locus `D(t i)` is an affine open of `A`, and its coordinate ring is generated over `k`
by the ratios `t j / t i`.

* `AV.Chart.ofAffineOpen`: the chart of `A` with coordinate ring `Γ(A, U)`, for an affine
  open `U`. A point `g` of the chart evaluates a section `s` over `U` to `g s`
  (`Chart.ofAffineOpen_eval`), and the points of the chart are the points supported in `U`
  (`Chart.exists_ofAffineOpen_point_iff`).
* `AV.exists_chart_ratios`: the chart of `D(t i)` with its ratio generators.
* `AV.exists_symmetric_atlas`: a finite atlas of such charts, from the Segre product of a
  projective embedding with its composite with inversion; inversion permutes the coordinates.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {A : AbVar k}

namespace Chart

/-- The `k`-algebra structure on the sections of `A` over an open, through the structure
morphism. -/
abbrev sectionsAlgebra (U : A.sch.left.Opens) : Algebra k Γ(A.sch.left, U) :=
  ((A.sch.hom.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom).toAlgebra

variable {U : A.sch.left.Opens} (hU : IsAffineOpen U)

theorem fromSpec_comp_hom :
    letI := sectionsAlgebra U
    hU.fromSpec ≫ A.sch.hom = Spec.map (CommRingCat.ofHom (algebraMap k Γ(A.sch.left, U))) := by
  let := sectionsAlgebra U
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec A.sch.hom (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The chart of `A` with coordinate ring `Γ(A, U)`, for an affine open `U`. -/
def ofAffineOpen : Chart A where
  R := Γ(A.sch.left, U)
  alg := sectionsAlgebra U
  inclusion := Over.homMk hU.fromSpec (fromSpec_comp_hom hU)
  isOpen := inferInstanceAs (IsOpenImmersion hU.fromSpec)

theorem algebraMap_ofAffineOpen (c : k) :
    algebraMap k (ofAffineOpen hU).R c =
      A.sch.hom.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of k)).inv c) :=
  rfl

theorem fromSpec_appLE_self :
    hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(A.sch.left, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  convert Category.comp_id _
  exact (Spec Γ(A.sch.left, U)).presheaf.map_id _

/-- A point of the chart evaluates a section over `U` to its value. -/
theorem ofAffineOpen_eval {K : Type} [Field K] [Algebra k K]
    (g : (ofAffineOpen hU).R →ₐ[k] K) (s : Γ(A.sch.left, U)) :
    (schemePt ((ofAffineOpen hU).point g)).eval (A.sch.left.rawOf U s) = g s := by
  let f' : Sp (ofAffineOpen hU).R ⟶ A.sch.left := hU.fromSpec
  have h : ⊤ ≤ f' ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have e1 : f'.rawMap (A.sch.left.rawOf U s) = Sp.raw (R := (ofAffineOpen hU).R) s := by
    rw [Scheme.pt.rawMap_rawOf_appLE (R := (ofAffineOpen hU).R) ⟨f'⟩ U h s]
    congr 1
    change (Scheme.ΓSpecIso _).hom (hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge s) = s
    rw [fromSpec_appLE_self, Iso.inv_hom_id_apply]
  have e2 : schemePt ((ofAffineOpen hU).point g) = f'.pt (Sp.pt g.toRingHom) := rfl
  rw [e2, Scheme.pt.eval_pt, e1]
  exact (Sp.eval_raw (Sp.pt g.toRingHom) _).trans (by rw [Sp.toRingHom_pt]; rfl)

/-- The underlying point of a `K`-point of `A`. -/
theorem range_left_subset {K : Type} [Field K] [Algebra k K] (x : A.Point K) :
    Set.range (Additive.toMul x).left ⊆ {(schemePt x).support} := by
  rintro _ ⟨q, rfl⟩
  rw [Set.mem_singleton_iff, Subsingleton.elim (α := PrimeSpectrum K) q (IsLocalRing.closedPoint K)]
  rfl

/-- The points of the chart are the points supported in `U`. -/
theorem exists_ofAffineOpen_point_iff {K : Type} [Field K] [Algebra k K] (x : A.Point K) :
    (∃ g : (ofAffineOpen hU).R →ₐ[k] K, (ofAffineOpen hU).point g = x) ↔
      (schemePt x).support ∈ U := by
  constructor
  · rintro ⟨g, rfl⟩
    have : (schemePt ((ofAffineOpen hU).point g)).support ∈ Set.range hU.fromSpec := ⟨_, rfl⟩
    rwa [hU.range_fromSpec] at this
  · intro hx
    obtain ⟨f, hf⟩ := lift_spec_patch (ofAffineOpen hU).inclusion (Additive.toMul x) fun y hy => by
      rw [Set.mem_singleton_iff.mp (range_left_subset x hy)]
      change _ ∈ Set.range hU.fromSpec
      rwa [hU.range_fromSpec]
    exact ⟨f, congrArg Additive.ofMul hf⟩

end Chart

section Generated

variable {ι : Type} {L : A.sch.left.Line} {t : ι → A.sch.left.Raw}

/-- Sections `t` whose morphism to projective space over `k` is a closed immersion cut out an
affine chart on the unit locus of each `t i`. Its coordinate ring is generated over `k` by
the ratios `t j / t i`, its points are those where `t i` does not vanish, and the generators
evaluate to the ratios of the values of `t`. -/
theorem exists_chart_ratios (ht : L.Generates t)
    [IsClosedImmersion (prod.lift A.sch.hom ht.hom)] (i : ι) :
    ∃ (C : Chart A) (r : ι → C.R), Algebra.adjoin k (Set.range r) = ⊤ ∧
      (∀ {K : Type} [Field K] [Algebra k K] (x : A.Point K),
        (∃ g : C.R →ₐ[k] K, C.point g = x) ↔ (schemePt x).eval (t i) ≠ 0) ∧
      ∀ {K : Type} [Field K] [Algebra k K] (g : C.R →ₐ[k] K) (j : ι),
        g (r j) * (schemePt (C.point g)).eval (t i) = (schemePt (C.point g)).eval (t j) := by
  set f := prod.lift A.sch.hom ht.hom with hf
  have hpre : f ⁻¹ᵁ PSpace.relChart (Spec (.of k)) i = A.sch.left.unitOpen (t i) :=
    ht.preimage_relChart A.sch.hom i
  have hU : IsAffineOpen (A.sch.left.unitOpen (t i)) :=
    hpre ▸ (PSpace.isAffineOpen_relChart (Spec (.of k)) i).preimage f
  have hle : A.sch.left.unitOpen (t i) ≤ ht.hom ⁻¹ᵁ PSpace.chart i := (ht.preimage_chart i).ge
  let C := Chart.ofAffineOpen hU
  let r : ι → C.R := fun j => ht.hom.appLE (PSpace.chart i) _ hle (PSpace.ratio i j)
  refine ⟨C, r, ?_, fun x => ?_, fun g j => ?_⟩
  · -- every section over the unit locus is a polynomial in the ratios
    have key : ∀ (V : A.sch.left.Opens) (e : V = f ⁻¹ᵁ PSpace.relChart (Spec (.of k)) i),
        Function.Surjective (f.appLE (PSpace.relChart (Spec (.of k)) i) V e.le) := by
      rintro V rfl
      rw [Scheme.Hom.appLE_eq_app]
      exact f.app_surjective _ (PSpace.isAffineOpen_relChart (Spec (.of k)) i)
    rw [eq_top_iff]
    rintro s -
    obtain ⟨c, rfl⟩ := key _ hpre.symm s
    obtain ⟨P, rfl⟩ := (PSpace.relChartSpecEquiv (.of k) i).surjective c
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [PSpace.relChartSpecEquiv_C, ← CommRingCat.comp_apply]
      erw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_congr_hom_apply (prod.lift_fst _ _)]
      exact Subalgebra.algebraMap_mem _ a
    | add P Q hP hQ =>
      rw [map_add, map_add]
      exact add_mem hP hQ
    | mul_X P j hP =>
      have hsnd : f ≫ prod.snd = ht.hom := prod.lift_snd _ _
      rw [map_mul, map_mul, PSpace.relChartSpecEquiv_X]
      refine mul_mem hP (Algebra.subset_adjoin ⟨j.1, ?_⟩)
      exact (Scheme.Hom.appLE_congr_hom_apply hsnd.symm hle (PSpace.ratio i j.1)).trans
        (PSpace.appLE_relRatio (i := i) f _ hpre.ge j.1).symm
  · rw [Chart.exists_ofAffineOpen_point_iff, (ht.reg i).mem_unitOpen, Scheme.pt.eval_def]
    exact ⟨fun h => (h.map _).ne_zero, fun h => isUnit_of_map_unit _ _ (isUnit_iff_ne_zero.mpr h)⟩
  · have hx : (schemePt (C.point g)).support ∈ A.sch.left.unitOpen (t i) :=
      (Chart.exists_ofAffineOpen_point_iff hU _).mp ⟨g, rfl⟩
    have key := ht.hasCoords.mul_appLE_ratio i j hle _ hx
    have e := Chart.ofAffineOpen_eval hU g (r j)
    rw [← e, ← map_mul]
    apply Scheme.pt.eval_congr
    rw [Pi.mul_apply, A.sch.left.rawOf_apply _ hx, mul_comm]
    exact key

/-- Pulling a section back along inversion evaluates it at the opposite point. -/
theorem eval_inv_rawMap {K : Type} [Field K] [Algebra k K] (x : A.Point K) (s : A.sch.left.Raw) :
    (schemePt x).eval ((GrpObj.inv : A.sch ⟶ A.sch).left.rawMap s) = (schemePt (-x)).eval s := by
  have ei : (Additive.ofMul (Additive.toMul x ≫ (GrpObj.inv : A.sch ⟶ A.sch)) : A.Point K) =
      -x := by
    rw [GrpObj.inv_eq_inv, GrpObj.comp_inv, Category.comp_id]
    rfl
  rw [← Scheme.pt.eval_pt, ← ei]
  rfl

/-- A finite atlas of affine charts of `A` whose coordinates are permuted by inversion.
Take a projective embedding of `A` and the Segre product of its composite with inversion
and itself. The products `[-1]^* s_a · s_b` are coordinates of a closed embedding, and
inversion exchanges `(a, b)` with `(b, a)`. The unit locus of each coordinate is an affine
chart whose ring is generated by the ratios of the coordinates. -/
theorem exists_symmetric_atlas (A : AbVar k) (K : Type) [Field K] [Algebra k K] :
    ∃ (n : ℕ) (C : Fin n → Chart A) (r : ∀ i, Fin n → (C i).R) (v : A.Point K → Fin n → K)
      (perm : Equiv.Perm (Fin n)),
      (∀ i, Algebra.adjoin k (Set.range (r i)) = ⊤) ∧ (∀ x, ∃ i, v x i ≠ 0) ∧
      (∀ x i, (∃ g : (C i).R →ₐ[k] K, (C i).point g = x) ↔ v x i ≠ 0) ∧
      (∀ i (g : (C i).R →ₐ[k] K) j, g (r i j) = v ((C i).point g) j / v ((C i).point g) i) ∧
      ∀ x j, v (-x) j = v x (perm j) := by
  have := Standard.AbVar.isProjective A
  obtain ⟨L, hL⟩ := IsProjective.exists_isVeryAmple A.sch.hom
  obtain ⟨σ, hσ, s, hs, hi⟩ := LineBundle.isVeryAmple_iff.mp hL
  have ht := (hs.pull (GrpObj.inv : A.sch ⟶ A.sch).left).mul hs
  have : IsImmersion (prod.lift A.sch.hom ht.hom) := by
    rw [Standard.Generates.hom_mul (hs.pull (GrpObj.inv : A.sch ⟶ A.sch).left) hs]
    exact Standard.isImmersion_prod_lift_segre A.sch.hom _ hs.hom
  have : IsClosedImmersion (prod.lift A.sch.hom ht.hom) :=
    Standard.isClosedImmersion_of_isImmersion A.sch.hom ht.hom
  choose C r hgen hpatch hratio using fun i : σ × σ => exists_chart_ratios ht i
  let e := Finite.equivFin (σ × σ)
  refine ⟨Nat.card (σ × σ), fun m => C (e.symm m), fun m j => r (e.symm m) (e.symm j),
    fun x m => (schemePt x).eval
      ((GrpObj.inv : A.sch ⟶ A.sch).left.rawMap (s (e.symm m).1) * s (e.symm m).2),
    e.symm.trans ((Equiv.prodComm σ σ).trans e), fun m => ?_, fun x => ?_, fun x m => ?_,
    fun m g j => ?_, fun x j => ?_⟩
  · rw [← hgen (e.symm m), ← e.symm.surjective.range_comp]
    rfl
  · obtain ⟨q, hq⟩ := ht.exists_isUnit (schemePt x).support
    refine ⟨e q, ?_⟩
    dsimp only
    rw [e.symm_apply_apply, Scheme.pt.eval_def]
    exact (hq.map (schemePt x).evalOs).ne_zero
  · exact hpatch (e.symm m) x
  · exact eq_div_of_mul_eq ((hpatch (e.symm m) _).mp ⟨g, rfl⟩) (hratio (e.symm m) g (e.symm j))
  · simp only [Equiv.trans_apply, Equiv.prodComm_apply, Equiv.symm_apply_apply, Prod.fst_swap,
      Prod.snd_swap, map_mul, eval_inv_rawMap, neg_neg]
    exact mul_comm _ _

end Generated

end

end SectionConjecture.AV
