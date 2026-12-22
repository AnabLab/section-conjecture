import SectionConjecture.AbelianVarieties.Local.Auxiliary

/-!
# Compactness for the local logarithm

For points of a proper scheme over a proper normed field, every
ultrafilter admits a chart with converging coordinates. The affine
source of the chart is allowed to have infinitely many generators.
We obtain it in an auxiliary base change of the original scheme.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {I : Type} {u : Ultrafilter I}

open CategoryTheory.Limits

variable {X : Over (Spec (.of k))}

lemma choose_on_tail {α : Type} {P : I → α → Prop} (h : ∀ᶠ i in u, ∃ a, P i a) :
    ∃ v : I → α, ∀ᶠ i in u, P i (v i) := by
  classical
  obtain ⟨i, a, _⟩ := h.exists
  refine ⟨fun i => if hi : ∃ a, P i a then hi.choose else a, ?_⟩
  filter_upwards [h] with i hi
  rw [dite_eq_left hi]
  exact hi.choose_spec

/-- Lift a Zariski-convergent family into one affine chart. -/
lemma patch (v : I → (spec k L ⟶ X)) (w : X.left)
    (h : Tendsto (fun i => (v i).left (default : PrimeSpectrum L)) u (𝓝 w)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S)
      (j : spec k S ⟶ X) (x : I → S →ₐ[k] L) (q : PrimeSpectrum S),
      j.left q = w ∧ Tendsto (fun i => support (x i)) u (𝓝 q) ∧
      ∀ᶠ i in u, specMap (x i) ≫ j = v i := by
  obtain ⟨S, r, a, j, hj, q, rfl⟩ := SAV.exists_spec_patch (X := X) w
  have hh : ∀ᶠ i in u, ∃ g : S →ₐ[k] L, specMap g ≫ j = v i := by
    filter_upwards [h.eventually ((IsOpenImmersion.isOpen_range j.left).mem_nhds
      (Set.mem_range_self q))] with i hi
    apply SAV.lift_spec_patch
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum L) z default]
    exact hi
  obtain ⟨x, hx⟩ := choose_on_tail hh
  refine ⟨S, r, a, j, x, q, rfl, ?_, hx⟩
  apply j.left.isOpenEmbedding.isInducing.tendsto_nhds_iff.mpr
  refine h.congr' ?_
  filter_upwards [hx] with i hi
  rw [← hi]
  exact congrArg j.left (spec_support (x i))

variable {G : AbVar k}

/-- Lift the auxiliary support through the proper base change. -/
theorem lift_family (y : I → G.Point L) (e : I → R →ₐ[k] L) (a : R →ₐ[k] L)
    (he : Tendsto (fun i => support (e i)) u (𝓝 (support a))) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (f : spec k S ⟶ G.sch)
      (x : I → S →ₐ[k] L) (q : PrimeSpectrum S) (r : R →ₐ[k] S),
      Tendsto (fun i => support (x i)) u (𝓝 q) ∧
      (∀ t : R, a t = 0 → r t ∈ q.asIdeal) ∧
      ∀ᶠ i in u, specMap (x i) ≫ f = Additive.toMul (y i) ∧ (x i).comp r = e i := by
  let π := G.sch.hom
  let b := (spec k R).hom
  let X := Over.mk (pullback.fst π b ≫ π)
  let F : X ⟶ G.sch := Over.homMk (pullback.fst π b) rfl
  let B : X ⟶ spec k R := Over.homMk (pullback.snd π b) pullback.condition.symm
  have hw (i : I) : (Additive.toMul (y i)).left ≫ π = (specMap (e i)).left ≫ b :=
    (Additive.toMul (y i)).w.trans (specMap (e i)).w.symm
  let v (i : I) : spec k L ⟶ X :=
    Over.homMk (pullback.lift _ _ (hw i)) (by
      change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ _ = _
      rw [pullback.lift_fst_assoc]
      exact (Additive.toMul (y i)).w)
  have hF (i : I) : v i ≫ F = Additive.toMul (y i) := by ext1; exact pullback.lift_fst _ _ _
  have hB (i : I) : v i ≫ B = specMap (e i) := by ext1; exact pullback.lift_snd _ _ _
  let z (i : I) : X.left := (v i).left (default : PrimeSpectrum L)
  have hproper : UniversallyClosed B.left := by
    change UniversallyClosed (pullback.snd G.sch.hom (spec k R).hom)
    infer_instance
  have ht : Tendsto B.left (u.map z) (𝓝 (support a)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    refine he.congr' (Eventually.of_forall fun i => ?_)
    rw [← spec_support, ← hB]
    rfl
  obtain ⟨w, hw', hwlim⟩ := (isProperMap_iff_ultrafilter.mp B.left.isProperMap).2 ht
  obtain ⟨S, sr, sa, j, x, q, hq, hx, hv⟩ := patch v w hwlim
  obtain ⟨r, hr⟩ := SAV.specMap_surjective (j ≫ B)
  refine ⟨S, sr, sa, j ≫ F, x, q, r, hx, ?_, ?_⟩
  · have hm : (specMap r).left q = support a := by
      rw [hr]
      change B.left (j.left q) = _
      rw [hq, hw']
    intro t ht
    change t ∈ ((specMap r).left q : PrimeSpectrum R).asIdeal
    rw [hm]
    exact ht
  · filter_upwards [hv] with i hi
    constructor
    · rw [← Category.assoc, hi, hF]
    · apply SAV.specMap_injective
      rw [SAV.specMap_comp, hr, ← Category.assoc, hi, hB]

/-- The affine compactness statement for arbitrary geometric points
over L. It will be applied to the successive multiples of one point. -/
theorem compact [ProperSpace L] (u : Ultrafilter I) (y : I → G.Point L) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra k S) (f : spec k S ⟶ G.sch)
      (x : I → S →ₐ[k] L) (b : S →ₐ[k] L),
      (∀ s, Tendsto (fun i => x i s) u (𝓝 (b s))) ∧
      ∀ᶠ i in u, specMap (x i) ≫ f = Additive.toMul (y i) := by
  obtain ⟨R, rr, ra, e, a, he, ht⟩ := test k L u
  obtain ⟨S, sr, sa, f, x, q, r, hq, hr, hv⟩ := lift_family y e a he
  obtain ⟨b, hb⟩ := affine_limit x q hq (by
    intro v h
    obtain ⟨t, hat, het⟩ := ht v h
    refine ⟨r t, hr t hat, ?_⟩
    filter_upwards [hv] with i hi
    change (x i).comp r t = _
    rw [hi.2, het])
  exact ⟨S, sr, sa, f, x, b, hb, hv.mono (fun _ hi => hi.1)⟩

end
end SectionConjecture.AV.Local
