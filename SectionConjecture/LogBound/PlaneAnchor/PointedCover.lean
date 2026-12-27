import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedPoints
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PathAction
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtFieldPath

/-!
# A finite étale pointed cover controlling all arithmetic loops

Let `J` be a hall (a smooth geometrically integral affine over a number field with a complex
point) and `U` a neighbourhood of the trivial loop in its étale loop space. The file constructs
a finite étale pointed cover `H` of `J`, itself a hall over a possibly larger number field, such
that all étale loops of `H` at its base point have their image in `U`. This is target C2.20 of the
plan on issue #2721.

A neighbourhood of the trivial loop contains all loops that fix one solution `s` on one finite
étale algebra `B` over `J.A`. The solution is a complex point of `Spec B`. The cover is the summand
of `B` through this point, with its own field of constants. On it `s` becomes the restriction of
the tautological solution, which every loop fixes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Transport

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Topology

namespace PointedCover

/-- A neighbourhood of the trivial loop contains all loops that fix one solution on one finite
étale algebra. -/
lemma exists_test (J : Hall) (U : Set (J.Route J.a J.a)) (hU : U ∈ 𝓝 (.refl _)) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra J.A B) (_ : Algebra.Etale J.A B)
      (_ : Module.Finite J.A B) (s : Sol J.a.toRingHom B),
      ∀ k : J.Route J.a J.a, k.sol s = s → k ∈ U := by
  obtain ⟨B, _, _, _, _, s, hs⟩ := Site.FPath.nhds_basis_sol _ hU
  refine ⟨B, _, _, inferInstance, inferInstance, EtalePathAction.read _ s, fun k hk => hs k ?_⟩
  rw [Site.FPath.trSol_refl]
  exact (EtalePathAction.read _).injective hk

/-- A solution on a finite étale algebra over a hall factors through a finite étale anchored
cover by a hall, namely the summand through the corresponding complex point. -/
lemma exists_cover (J : Hall) {B : Type} [CommRing B] [Algebra J.A B] [Algebra.Etale J.A B]
    [Module.Finite J.A B] (s : Sol J.a.toRingHom B) :
    ∃ (H : Hall) (f : Hom H J) (g : B →+* H.A), f.Anchored ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      f.ψ = g.comp (algebraMap J.A B) ∧ H.a.toRingHom.comp g = s.toRingHom := by
  let := Algebra.compHom B (algebraMap J.E J.A)
  have : IsScalarTower J.E J.A B := .of_algebraMap_eq' rfl
  have : Algebra.Smooth J.E B := .comp J.E J.A B
  let x : B →ₐ[J.E] ℂ := ⟨s.toRingHom, fun c => (s.commutes _).trans (J.a.commutes c)⟩
  obtain ⟨H, g, hg, hx⟩ := ReturnBounds.hall_of_smooth x
  change _ = s.toRingHom at hx
  obtain ⟨f, hf, ha⟩ := ReturnBounds.hom_of_point J.a H.a (g.comp (algebraMap J.A B)) (by
    rw [← RingHom.comp_assoc, hx]
    exact RingHom.ext s.commutes)
  refine ⟨H, f, g, ha, ?_, ?_, hf, hx⟩
  · rw [hf]
    exact (RingHom.Finite.of_surjective g hg.surj).comp
      (RingHom.finite_algebraMap.mpr inferInstance)
  · rw [hf]
    exact ReturnBounds.etale_comp (RingHom.etale_algebraMap.mpr inferInstance) hg.etale

/-- If a solution factors through an anchored cover, then the image of every loop of the cover
fixes it: upstairs it is a restriction of the tautological solution. -/
lemma send_sol {H J : Hall} (f : Hom H J) (e : f.pt H.a = J.a)
    {B : Type} [CommRing B] [Algebra J.A B] [Algebra.Etale J.A B] [Module.Finite J.A B]
    (s : Sol J.a.toRingHom B) (g : B →+* H.A) (hf : f.ψ = g.comp (algebraMap J.A B))
    (hs : H.a.toRingHom.comp g = s.toRingHom) (r : H.Route H.a H.a) :
    (f.send e e r).sol s = s := by
  let b : Sol H.a.toRingHom H.A := ⟨H.a.toRingHom, fun _ => rfl⟩
  have h := f.sol_send e e g hf.symm r s b hs.symm
  ext a
  calc
    _ = r.sol b (g a) := DFunLike.congr_fun h a
    _ = H.a (g a) := (r.sol b).commutes (g a)
    _ = s a := DFunLike.congr_fun hs a

end PointedCover

/-- Shrink the arithmetic image, with the component and its constant
field selected through the original complex point. -/
theorem pointed_cover (J : Hall) (U : Set (J.Route J.a J.a))
    (hU : U ∈ 𝓝 (.refl _)) :
    ∃ (H : Hall) (f : Pass H J), f.Pointed ∧ f.ψ.Finite ∧ f.ψ.Etale ∧
      ∃ e : f.pt H.a = J.a, ∀ r : H.Route H.a H.a, f.send e e r ∈ U := by
  obtain ⟨B, _, _, _, _, s, hs⟩ := PointedCover.exists_test J U hU
  obtain ⟨H, f, g, ha, hfin, het, hf, hx⟩ := PointedCover.exists_cover J s
  obtain ⟨p, rfl, hp⟩ := ha.exists_pointed
  exact ⟨H, p, hp, hfin, het, ha, fun r =>
    hs _ (PointedCover.send_sol p.toHom ha s g hf hx r)⟩

end SectionConjecture.LogBound.PlaneAnchor.Transport
