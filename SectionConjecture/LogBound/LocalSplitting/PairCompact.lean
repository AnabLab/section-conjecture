import SectionConjecture.LogBound.LocalSplitting.PairOpen
import SectionConjecture.LogBound.LocalSplitting.ProjectorCompact

/-!
# A working compact for the two ordinary arguments

Trmark 119–141 and trchoice 46–60. The projection of the marked point
fixes the embedding of the arithmetic model. The independent argument
remains at the origin. The same compact works for all the conjugate
readings, even when the ring of the pair chart is defined over k.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback

open AlgebraicGeometry CategoryTheory Limits Topology OAI.NumberTheory.Transcendence
open SAV AV Vertical Projection Projection.Geometry Counterexample.Coordinates
attribute [local instance] completedAlgebra

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} (P : Projector G p) [Algebra P.F ℂ]
  (O : OriginChart (target P)) {A : Type} [CommRing A] [Algebra k A]

private theorem projected_ground (θ : k →+* ℂ) (v : (target P).Point k) (x : P.A.Point ℂ)
    (h : Sp.map θ ≫ (Additive.toMul v).left ≫
      pullback.fst P.A.sch.hom (Projection.Geometry.ground P) = (Additive.toMul x).left) :
    θ.comp P.incl = algebraMap P.F ℂ := by
  have hv : (Additive.toMul v).left ≫ pullback.snd P.A.sch.hom (Projection.Geometry.ground P) =
      𝟙 (Sp k) := (Over.w (Additive.toMul v)).trans (Spec.map_id _)
  have e : Sp.map (θ.comp P.incl) = Sp.map (algebraMap P.F ℂ) := by
    refine Eq.trans ?_ (Over.w (Additive.toMul x))
    rw [← h, Category.assoc, Category.assoc, pullback.condition,
      ← Category.assoc (Additive.toMul v).left, hv, Sp.map_comp]
    exact congrArg (fun x : Sp k ⟶ Sp P.F => Sp.map θ ≫ x) (Category.id_comp (Sp.map P.incl)).symm
  simpa only [Sp.pre_map] using congrArg Sp.pre e

omit [Algebra P.F ℂ] in
private theorem project_argument (l : O.R →ₐ[k] A) (b : A →+* ℂ)
    (θ : k →+* ℂ) (v : O.R →ₐ[k] k) (h : b.comp l.toRingHom = θ.comp v.toRingHom) :
    Sp.map b ≫ (Sp.map l.toRingHom ≫ O.inclusion.left) ≫
      pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
    Sp.map θ ≫ (Additive.toMul (O.toChart.point v)).left ≫
      pullback.fst P.A.sch.hom (Projection.Geometry.ground P) := by
  rw [Category.assoc, ← Sp.map_comp_assoc, h, Sp.map_comp_assoc,
    ← Category.assoc (Sp.map v.toRingHom)]
  rfl

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] (l r : O.R →ₐ[k] A) (q : A →ₐ[k] k)
  (hl : q.comp l = O.origin) (hr : q.comp r = O.origin)
  (hopen : IsOpenImmersion (pairMap O l r))

include hl hr hopen in
/-- Ring-level test for membership in the compact. The first argument
projects to the given complex point, and the second reads the origin
at the same embedding. -/
theorem compact_pairMap :
    letI : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap P.F ℂ) A), IsCompact K ∧
      ∀ᶠ y in 𝓝 (0 : (model P.A).pt (Vertical.base P.F ℂ)),
        ∀ (b : A →+* ℂ) (θ : k →+* ℂ) (v : O.R →ₐ[k] k),
          b.comp l.toRingHom = θ.comp v.toRingHom →
          b.comp r.toRingHom = θ.comp O.origin.toRingHom →
          Sp.map θ ≫ (Additive.toMul (O.toChart.point v)).left ≫
            pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
            (Additive.toMul ((points P.A ℂ).symm y)).left →
          ∃ z ∈ K, z.toRingHom = b := by
  let : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
  obtain ⟨K, hK, H⟩ := compact_projector_pair P (pairMap O l r) (pairMap_base O l r) q
    (pairMap_origin_left O l r q hl) (pairMap_origin_right O l r q hr)
  refine ⟨K, hK, ?_⟩
  filter_upwards [H] with y hy b θ v h₁ h₂ h
  have hθ := projected_ground P θ _ _ h
  have hb : b.comp (algebraMap k A) = θ := by
    refine RingHom.ext fun c => ?_
    have hc := RingHom.congr_fun h₁ (algebraMap k O.R c)
    change b (l (algebraMap k O.R c)) = θ (v (algebraMap k O.R c)) at hc
    rw [l.commutes, v.commutes] at hc
    exact hc
  let z : Sol (algebraMap P.F ℂ) A := ⟨b, fun c =>
    (RingHom.congr_fun hb (P.incl c)).trans (RingHom.congr_fun hθ c)⟩
  refine ⟨z, hy z ?_ ?_, rfl⟩
  · rw [← Category.assoc (pairMap O l r), pairMap_fst]
    exact (project_argument P O l b θ v h₁).trans h
  · rw [← Category.assoc (pairMap O l r), pairMap_snd]
    refine (project_argument P O r b θ O.origin h₂).trans ?_
    rw [O.point_origin, projected_zero P, ← Sp.map_comp_assoc, hθ]
    exact congrArg (fun x : P.A.Point ℂ => (Additive.toMul x).left)
      (P.A.map (Algebra.ofId P.F ℂ)).map_zero

omit [Algebra k A] [CharZero k] [Algebra.IsAlgebraic ℚ k] in
private theorem read_argument {R T : Type} [CommRing R] [CommRing T]
    (π : A →+* R) (j : T →+* A) (v : T →+* k) (b : R →+* qbar)
    (g : qbar ≃ₐ[ℚ] qbar) (τ : qbar →+* ℂ) (ι : k →+* qbar)
    (h : b.comp (π.comp j) = (g.symm.toRingEquiv.toRingHom.comp ι).comp v) :
    (((τ.comp g.toRingEquiv.toRingHom).comp b).comp π).comp j = (τ.comp ι).comp v := by
  rw [RingHom.comp_assoc, RingHom.comp_assoc, h]
  exact RingHom.ext fun x => congrArg τ (g.apply_symm_apply _)

include hl hr hopen in
/-- Change the reading by the same automorphism that was used for the
ordinary arguments. The resulting restriction to the pair chart lies
in the compact used to bound the prices on the full finite cover. -/
theorem compact_pairMap_cover {D E : Type} [CommRing D] [CommRing E] [Algebra D E]
    (m : D →+* A) :
    letI : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
    ∃ K : Set (Sol (algebraMap P.F ℂ) A), IsCompact K ∧
      ∀ᶠ y in 𝓝 (0 : (model P.A).pt (Vertical.base P.F ℂ)),
        ∀ (b : Cover m E →+* qbar) (g : qbar ≃ₐ[ℚ] qbar) (τ : qbar →+* ℂ)
          (ι : k →+* qbar) (v : O.R →ₐ[k] k),
          let χ := g.symm.toRingEquiv.toRingHom.comp ι
          b.comp ((algebraMap A (Cover m E)).comp l.toRingHom) = χ.comp v.toRingHom →
          b.comp ((algebraMap A (Cover m E)).comp r.toRingHom) = χ.comp O.origin.toRingHom →
          Sp.map (τ.comp ι) ≫ (Additive.toMul (O.toChart.point v)).left ≫
            pullback.fst P.A.sch.hom (Projection.Geometry.ground P) =
            (Additive.toMul ((points P.A ℂ).symm y)).left →
          ∃ z ∈ K, ((τ.comp g.toRingEquiv.toRingHom).comp b).comp (algebraMap A (Cover m E)) =
            z.toRingHom := by
  let : Algebra P.F A := ((algebraMap k A).comp P.incl).toAlgebra
  obtain ⟨K, hK, H⟩ := compact_pairMap P O l r q hl hr hopen
  refine ⟨K, hK, ?_⟩
  filter_upwards [H] with y hy b g τ ι v χ h₁ h₂ h
  obtain ⟨z, hz, e⟩ := hy _ (τ.comp ι) v
    (read_argument _ _ _ b g τ ι h₁) (read_argument _ _ _ b g τ ι h₂) h
  exact ⟨z, hz, e.symm⟩

end SectionConjecture.LogBound.LocalSplitting.Receiver.Pullback
