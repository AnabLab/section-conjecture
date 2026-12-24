import SectionConjecture.PartI.LevelChart

/-!
# Lifting a base tuple to the cover charts (draft Theorem 7.5, `thm:cutoff`)

In the proof of Theorem 7.5 (layerfinite.tex l.234–236 and l.246–247) the level `b` tuple over a
base tuple comes from evaluating the charts of the cover through the residue maps of the marks of
the tuple. These are the steps of `exists_levelChartRing_hom_of_mem_baseTuples` in
`PartI/LevelTuples.lean`:

* `exists_piTensorProduct_algHom`: algebra maps out of finitely many commutative algebras give an
  algebra map out of their tensor product;
* `apply_eq_of_res_eq_of_mem_geomChart`: two elements of `Gal(Ω/F)` with the same restriction
  to `K̄` agree on the charts of `X_{K̄}`;
* `apply_mem_of_mem_levelChart`: a valuation ring containing the image of a chart of `X_{K̄}`
  contains the image of the chart of the cover over it;
* `levelChartMap_chartCoord`: the map `ChartRing K F E s → LevelChartRing U s` on a coordinate;
* `exists_levelRing_hom_of_markedTuple`: at one coordinate, the residue map of the mark of a
  tuple extends to the chart of the cover, after an element of `Gal(Ω/F)` over `U`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped NumberField

/-- **The tensor product of algebra maps.** Algebra maps `fᵢ : Aᵢ → S` from finitely many
commutative `R`-algebras to a commutative `R`-algebra `S` give an algebra map `⨂ᵢ Aᵢ → S` that is
`fᵢ` on the factor `Aᵢ`: the lift of the multilinear map `(aᵢ) ↦ ∏ᵢ fᵢ aᵢ`. -/
theorem exists_piTensorProduct_algHom {R ι S : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] {A : ι → Type*} [∀ i, CommSemiring (A i)] [∀ i, Algebra R (A i)]
    [CommSemiring S] [Algebra R S] (f : ∀ i, A i →ₐ[R] S) :
    ∃ F : PiTensorProduct R A →ₐ[R] S,
      ∀ i a, F (PiTensorProduct.singleAlgHom (R := R) (A := A) i a) = f i a := by
  let M := (MultilinearMap.mkPiAlgebra R ι S).compLinearMap fun i ↦ (f i).toLinearMap
  refine ⟨PiTensorProduct.liftAlgHom M (by simp [M]) (fun x y ↦ by
    simp only [M, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
      Pi.mul_apply, AlgHom.toLinearMap_apply, map_mul, Finset.prod_mul_distrib]), fun i a ↦ ?_⟩
  change PiTensorProduct.lift M (PiTensorProduct.tprod R (MonoidHom.mulSingle A i a)) = f i a
  simp only [PiTensorProduct.lift.tprod, M, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, AlgHom.toLinearMap_apply]
  rw [Fintype.prod_eq_single i fun j hj ↦ by
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, map_one]]
  rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
  {E : IntermediateField ℚ K}

omit [NumberField K] in
/-- Two elements of `Gal(Ω/F)` with the same restriction to `K̄` agree on the charts of `X_{K̄}`,
which are generated over `K̄` by elements of `F`. -/
theorem apply_eq_of_res_eq_of_mem_geomChart {g g' : Gal(Ω F / F)} (h : res K F g = res K F g')
    {b : Bool} {a : Ω F} (ha : a ∈ geomChart K F b) : g a = g' a := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨y, -, rfl⟩ := hx
    rw [AlgEquiv.commutes, AlgEquiv.commutes]
  | algebraMap k =>
    change g (k : Ω F) = g' (k : Ω F)
    rw [← res_apply_coe K F g k, ← res_apply_coe K F g' k, h]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

omit [NumberField K] in
/-- A valuation ring of `Ω` that contains the image of the chart `geomChart K F b` under a ring
endomorphism `g` of `Ω` contains the image of the chart `levelChart K F U b` of the cover. The
elements of the latter are integral over the chart, and a valuation ring is integrally closed (as
in `chartBase_le_comap`). -/
theorem apply_mem_of_mem_levelChart (W : ValuationSubring (Ω F)) (g : Ω F →+* Ω F)
    {U : Subgroup (Pi1 K F)} {b : Bool} (hW : ∀ a ∈ geomChart K F b, g a ∈ W) {a : Ω F}
    (ha : a ∈ levelChart K F U b) : g a ∈ W := by
  let φ : geomChart K F b →+* W :=
    (g.comp (geomChart K F b).val.toRingHom).codRestrict W.toSubring fun x ↦ hW x x.2
  have hint : IsIntegral W (g a) :=
    IsIntegral.map_of_comp_eq φ g (RingHom.ext fun _ ↦ rfl) ha.1
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := Ω F)).mp hint
  exact hy ▸ y.property

open Classical in
/-- The map `ChartRing K F E s → LevelChartRing U s` on the coordinate `ι` is the inclusion of
the conjugate chart of `X` into the conjugate chart of the cover. -/
theorem levelChartMap_chartCoord (U : Subgroup (Pi1 K F)) (s : Coord K F E → Bool)
    (ι : Coord K F E) (a : ConjRing K F (s ι) ι) :
    levelChartMap U s (chartCoord s ι a) =
      PiTensorProduct.singleAlgHom (R := Kbar K F) (A := fun ι ↦ LevelRing K F E U (s ι) ι) ι
        (conjRingToLevelRing U (s ι) ι a) := by
  change levelChartMap U s (PiTensorProduct.tprod (Kbar K F)
      (MonoidHom.mulSingle (fun j ↦ ConjRing K F (s j) j) ι a)) =
    PiTensorProduct.tprod (Kbar K F) (MonoidHom.mulSingle (fun j ↦ LevelRing K F E U (s j) j) ι
      (conjRingToLevelRing U (s ι) ι a))
  simp only [levelChartMap, PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, AlgHom.toLinearMap_apply]
  congr 1
  funext j
  exact Pi.apply_mulSingle (fun j ↦ conjRingToLevelRing U (s j) j) (fun j ↦ map_one _) ι a j

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

/-- **The residue map of a mark on the chart of the cover** (draft Theorem 7.5, layerfinite.tex
l.234–236 and l.246–247). Let `t` be a marked tuple at the embedding `e`, and `χ` an evaluation
of the chart `s` with values in `t`. At the coordinate `ι`, `t` is the graph of `β ∘ r ∘ g₀` for a
mark `Z` at a place `w` and some `g₀ ∈ Gal(Ω/F)`. Choose `g` with image `f(res g₀)` in `π₁(X)`: it
lies over `U` (`hfU`), and it agrees with `g₀` on `K̄ · F`, since `res g = res g₀` (`hres`). So
the valuation ring of `Z` contains `g(geomChart K F (s ι))`, hence `g(levelChart K F U (s ι))`
(`apply_mem_of_mem_levelChart`), and `ρ = β ∘ r ∘ g` is a ring map on the chart of the cover.
By the constants condition of `t` it is `e` on `K̄`, for the twisted structure on `LevelRing`,
and it extends `χ` on the chart of `X`. -/
theorem exists_levelRing_hom_of_markedTuple {φ : AlgebraicClosure K ≃ₐ[K] Kbar K F}
    {f : GK K F → Pi1 K F} (hres : ∀ g, pi1Res K F (f g) = g) {U : Subgroup (Pi1 K F)}
    (hfU : ∀ g, f g ∈ U) {p : Nat.Primes} {e : Kbar K F →+* Qpbar p} (t : MarkedTuple φ f p e)
    {s : Coord K F E → Bool} (χ : ChartRing K F E s →+* Qpbar p)
    (hχ : ∀ ι (a : ConjRing K F (s ι) ι), (a.val, χ (chartCoord s ι a)) ∈ t.value ι.aut)
    (ι : Coord K F E) :
    ∃ (w : HeightOneSpectrum (𝓞 K)) (Z : MarkedPlace φ f (SAV.Place.finite w))
      (g : Gal(Ω F / F)) (β : AlgebraicClosure (SAV.Place.finite w).Completion →+* Qpbar p)
      (ρ : LevelRing K F E U (s ι) ι →+* Qpbar p),
      (g : Pi1 K F) ∈ U ∧ IsIntegralLocalEmbedding w β ∧
      (∀ c : Kbar K F, ρ (algebraMap (Kbar K F) (LevelRing K F E U (s ι) ι) c) = e c) ∧
      (∀ a : levelChart K F U (s ι), ∃ h : g a ∈ Z.W, ρ a = β (Z.r ⟨g a, h⟩)) ∧
      ∀ a : ConjRing K F (s ι) ι, ρ (conjRingToLevelRing U (s ι) ι a) = χ (chartCoord s ι a) := by
  obtain ⟨w, Z, g₀, β, -, hβ, hG⟩ := t.marked ι.aut
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := inertiaKernel K F) (f (res K F g₀))
  have hgU : (g : Pi1 K F) ∈ U := hg ▸ hfU _
  have hres' : res K F g = res K F g₀ := by
    have h := hres (res K F g₀)
    rwa [← hg] at h
  have hchart (a : ConjRing K F (s ι) ι) :
      ∃ hz : g₀ a.val ∈ Z.W, β (Z.r ⟨g₀ a.val, hz⟩) = χ (chartCoord s ι a) := by
    have h := hχ ι a
    rw [hG] at h
    exact h.2
  have hlevel : ∀ a ∈ levelChart K F U (s ι), g a ∈ Z.W := by
    refine fun a ha ↦ apply_mem_of_mem_levelChart Z.W g (fun x hx ↦ ?_) ha
    change g x ∈ Z.W
    rw [apply_eq_of_res_eq_of_mem_geomChart hres' hx]
    exact (hchart ⟨x, hx⟩).1
  let ρ : LevelRing K F E U (s ι) ι →+* Qpbar p :=
    β.comp (Z.r.toRingHom.comp (RingHom.codRestrict ((g : Ω F →+* Ω F).comp
      (levelChart K F U (s ι)).val.toRingHom) Z.W.toSubring fun x ↦ hlevel x x.property))
  refine ⟨w, Z, g, β, ρ, hgU, hβ, fun c ↦ ?_, fun a ↦ ⟨hlevel a a.2, rfl⟩, fun a ↦ ?_⟩
  · have h := t.constants ι.aut (ι.aut.symm c)
    rw [hG] at h
    obtain ⟨-, hz, hv⟩ := h
    change β (Z.r ⟨g₀ (ι.aut.symm c : Ω F), hz⟩) = e (ι.aut (ι.aut.symm c)) at hv
    rw [RingEquiv.apply_symm_apply] at hv
    have hgc : g (ι.aut.symm c : Ω F) = g₀ (ι.aut.symm c : Ω F) := by
      rw [← res_apply_coe K F g, ← res_apply_coe K F g₀, hres']
    rw [← hv]
    exact congrArg (fun z : Z.W ↦ β (Z.r z)) (Subtype.ext hgc)
  · obtain ⟨hz, hv⟩ := hchart a
    rw [← hv]
    exact congrArg (fun z : Z.W ↦ β (Z.r z))
      (Subtype.ext (apply_eq_of_res_eq_of_mem_geomChart hres' (show geomChart K F (s ι) from a).2))

end SectionConjecture.PartI
