import SectionConjecture.LogBound.LocalSplitting.PairPatch

/-!
# Common domain of the two charts of the independent argument

Trperiod 981–1013 and trmark 119–145. Restrict the right chart at the
origin so that both the coordinates for the perturbation and the
centred parameters on the original chart are formal coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting.Receiver

open SAV AV AlgebraicGeometry InverseChart Division

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G}
  {σ : Type} {u : σ → O.R} {B : Type} [CommRing B] [Algebra k B]

/-- The pullback of the principal parameter neighbourhood preserves
the given chart and also carries the centred parameters. -/
theorem exists_right_overlap (ν : Parameters O.origin u) (i : O.R →ₐ[k] B)
    (hi : IsOpenImmersion (Sp.map i.toRingHom)) (b : B →ₐ[k] k)
    (hb : b.comp i = O.origin) (δ : ν.J → B) (hδ : (algebraMap k B).FormalChart δ) :
    ∃ e : B, b e ≠ 0 ∧
      (algebraMap k (Localization.Away e)).FormalChart
        (algebraMap B (Localization.Away e) ∘ δ) ∧
      (algebraMap k (Localization.Away e)).FormalChart
        (algebraMap B (Localization.Away e) ∘ i ∘ ν.coord) := by
  have := smooth O
  obtain ⟨f, hf, hν⟩ := exists_formalChart (z := ν.coord) ν.basis
    fun j => (ν.linear_coord j).symm
  have hloc := RingHom.FormallyEtale.localization (A := Localization.Away (i f))
    (.powers (i f))
  refine ⟨i f, ?_, ?_, ?_⟩
  · exact (DFunLike.congr_fun hb f).symm ▸ hf
  · have h := hδ.postcomp hloc
    rwa [← IsScalarTower.algebraMap_eq] at h
  · let j := (IsScalarTower.toAlgHom k B (Localization.Away (i f))).comp i
    have hu : IsUnit (j f) := IsLocalization.Away.algebraMap_isUnit (i f)
    let g := Fractions.lift f j hu
    have he : i.toRingHom.Etale := (Sp.etale_map_iff _).mp inferInstance
    have hf' := RingHom.FormallyEtale.localization (A := Localization.Away f) (.powers f)
    have hg : g.toRingHom.FormallyEtale := by
      refine RingHom.FormallyEtale.of_comp hf'.formallyUnramified ?_
      have eq : g.toRingHom.comp (algebraMap O.R (Localization.Away f)) = j.toRingHom :=
        RingHom.ext (Fractions.lift_apply f j hu)
      rw [eq]
      exact he.formallyEtale.comp hloc
    convert hν.postcomp hg using 1
    · exact g.comp_algebraMap.symm
    · exact funext fun x => (Fractions.lift_apply f j hu (ν.coord x)).symm

end SectionConjecture.LogBound.LocalSplitting.Receiver
