import SectionConjecture.Standard.TateRestriction
import SectionConjecture.Standard.AbelianModel
import SectionConjecture.Standard.PureTransport
import SectionConjecture.Standard.PureReduction
import SectionConjecture.Standard.PureResidue

/-!
# Frobenius elements in a Tate representation

For each finite extension of the number field, infinitely many primes admit
an embedding of that extension into the field of p-adic numbers. The spread model reduces over the
prime residue field. Transport Frobenius through this reduction.
-/

namespace SectionConjecture.Standard

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Arith.Local IsLocalRing Filter PeriodRelations.EffectivePlaces
open LogBound.FixedField LogBound.Vertical
open OAI.AlgebraicGeometry.FunctionFieldBSD
open scoped OAI.NumberTheory.Transcendence.Arith.Local

/-- On a smooth proper model over a p-adic integer point, geometric Frobenius
has weight minus one in the generic fibre. -/
theorem pure_generic_of_integral {S : Scheme.{0}} {G : AGp S} (hG : G.AbVar)
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (s : S.pt ℤ_[p]) (g : GQp p) (hg : IsGeoFrob g p)
    (x : S.pt (Qpbar p))
    (hx : s.map ((algebraMap ℚ_[p] (Qpbar p)).comp (algebraMap ℤ_[p] ℚ_[p])) = x)
    (hfix : x.map g.toRingHom = x) :
    ∃ hFin : Module.Finite ℚ_[ℓ] (Tate.V (G.pt x) ℓ),
      letI := hFin
      PurePoly p (-1) (Tate.map ℓ (G.map g.toRingHom hfix)).charpoly := by
  let W := integers (Qpbar p)
  let t := s.map (algebraMap ℤ_[p] W)
  have := hG.proper
  have := hG.smooth
  obtain ⟨e, he⟩ := exists_padic_tateReduction_equiv G p ℓ hℓp t
  obtain ⟨hk, ht, h⟩ := he g (map_padicIntegerAction_base p s g)
  let a := s.map (residue (integers ℚ_[p]))
  have ha : a.map (algebraMap (res ℚ_[p]) (res (Qpbar p))) = t.map (residue W) := by
    unfold a t
    erw [Scheme.pt.map_map, Scheme.pt.map_map]
    exact congrArg s.map (RingHom.ext fun z => ResidueField.algebraMap_residue ..)
  obtain ⟨hf, hp⟩ := purePoly_residueAction hℓp hG a _ ha g hg ht
  have hx' : t.map (algebraMap W (Qpbar p)) = x := by
    unfold t
    rw [Scheme.pt.map_map, ← hx]
    rfl
  clear hx
  subst x
  have heF := Module.Finite.equiv e.symm
  exact ⟨heF, (purePoly_charpoly_iff_of_intertwines p (-1) e h).mpr hp⟩

set_option maxHeartbeats 400000 in
/-- Embeddings into ℚ_p integral on a ring of definition give a pure element
of the rational Tate representation over the algebraic closure of ℚ_p. -/
theorem localTatePure_of_model {F : Type} [Field F] [NumberField F]
    (A : SAV.AbVar F) {R : Subalgebra ℤ F} (B : AGp (Sp R))
    (hB : B.AbVar) (c : AGp.Cart (Sp.map R.val.toRingHom) (model A) B)
    {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    (u : F →+* ℚ_[p]) (hu : ∀ x : R, ‖u x‖ ≤ 1) :
    LocalTatePure A ℓ p u := by
  let K := Qpbar p
  let : Algebra F K := ((algebraMap ℚ_[p] K).comp u).toAlgebra
  obtain ⟨g, hg⟩ := exists_geoFrob p
  let σ : Gal(K/F) := { g.toRingEquiv with commutes' := fun x => g.commutes (u x) }
  refine ⟨σ, g.commutes, ?_⟩
  let y := base F K
  let x := (Sp.map R.val.toRingHom).pt y
  let s : (Sp R).pt ℤ_[p] := Sp.pt ((u.comp R.val.toRingHom).codRestrict (PadicInt.subring p) hu)
  have hx : s.map ((algebraMap ℚ_[p] K).comp (algebraMap ℤ_[p] ℚ_[p])) = x := by
    unfold s
    erw [show x = (Sp.map R.val.toRingHom).pt (base F K) from rfl, base,
      Sp.map_pt, Sp.toRingHom_pt, Sp.pt_map]
    rfl
  have hy : y.map g.toRingHom = y := base_map σ.toAlgHom
  have hfix : x.map g.toRingHom = x := by
    unfold x
    rw [← Scheme.pt.pt_map, hy]
  obtain ⟨hf, hp⟩ := pure_generic_of_integral hB hℓp s g hg x hx hfix
  have ha := Module.Finite.equiv
    (tateAddEquiv ℓ (c.pt (show (Sp.map R.val.toRingHom).pt y = x from rfl))).symm
  intro _
  apply (purePoly_tateMap_model_iff A σ ℓ p (-1)).mpr
  exact (purePoly_tateMap_cart_iff c rfl g.toRingHom hfix hy ℓ p (-1)).mpr hp

/-- Every open subgroup of the absolute Galois group contains elements whose
action on the Tate module is pure of weight minus one at infinitely many primes. -/
theorem frequently_tatePure {F : Type} [Field F] [NumberField F]
    (A : SAV.AbVar F) (ℓ : ℕ) [Fact ℓ.Prime] (H : OpenSubgroup (Gal(AlgebraicClosure F / F))) :
    ∃ᶠ q : Nat.Primes in cofinite, ∃ γ : H, TatePure A ℓ (AlgebraicClosure F) q γ.val := by
  obtain ⟨R, hR, B, hB, ⟨c⟩⟩ := exists_integral_abelian_model (model_abVar A)
  apply frequently_tatePure_in_subgroup A ℓ H
  filter_upwards [primes_eventually_maps_integral R.val.toRingHom,
    primes_tendsto.eventually (eventually_gt_atTop ℓ)] with q hq hℓ u
  exact localTatePure_of_model A B hB c hℓ.ne u (hq u)

end
end SectionConjecture.Standard
