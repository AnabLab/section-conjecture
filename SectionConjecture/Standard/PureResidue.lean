import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import SectionConjecture.Standard.PureFinite
import SectionConjecture.Standard.PureTransport

/-!
# Purity of Frobenius on the residue fibre
-/

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.PeriodRelations
open OAI.NumberTheory.Transcendence.Arith.Local
open EffectivePlaces (PurePoly)

/-- The purity theorem over a finite field applies at a point of the base of an abelian scheme,
via the geometric Frobenius on the rational Tate module of the fibre. -/
theorem purePoly_geometricTate_at_point {S : Scheme.{0}} {G : AGp S} (hG : G.AbVar)
    {k Ω : Type} [Field k] [Finite k] [Field Ω] [IsAlgClosed Ω]
    (s : S.pt k) (t : S.pt Ω) (i : k →+* Ω) (ht : s.map i = t)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) (σ : Ω →+* Ω)
    (hσ : ∀ x, (σ x) ^ Nat.card k = x) (hf : t.map σ = t) :
    ∃ hFin : Module.Finite ℚ_[ℓ] (Tate.V (G.pt t) ℓ),
      letI := hFin
      PurePoly (Nat.card k) (-1) (Tate.map ℓ (G.map σ hf)).charpoly := by
  let B := G.baseChange s.hom
  let a := G.cart s.hom
  have hB : B.AbVar := hG.of_cart a
  have ha : s.hom.pt (Sp.pt i) = t :=
    Scheme.pt.ext (congrArg Scheme.pt.hom ht)
  let := Fintype.ofFinite k
  have hp (z : k) : (i z) ^ Nat.card k = i z := by
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hi : σ.comp i = i := by
    apply RingHom.ext
    intro z
    calc
      σ (i z) = σ ((i z) ^ Nat.card k) := congrArg σ (hp z).symm
      _ = (σ (i z)) ^ Nat.card k := map_pow σ _ _
      _ = i z := hσ _
  have hx : (Sp.pt i).map σ = Sp.pt i := by rw [Sp.pt_map, hi]
  let r : FFPoly.Result B := FFPoly.Available.functionBSD.result hB.toGood
  let : Module.Finite ℚ_[ℓ] (Tate.V (B.pt (Sp.pt i)) ℓ) :=
    Tate.finiteV _ ℓ (r.torsion_finite i ℓ hℓ)
  let hFin : Module.Finite ℚ_[ℓ] (Tate.V (G.pt t) ℓ) :=
    Module.Finite.equiv (tateAddEquiv ℓ (a.pt ha))
  refine ⟨hFin, ?_⟩
  exact (purePoly_tateMap_cart_iff a ha σ hf hx ℓ _ _).mp
    (purePoly_geometricTate hB i ℓ hℓ σ hσ hx)

/-- The residue action of local geometric Frobenius is pure of weight `-1` on the rational
Tate module of the fibre over the algebraic closure of the residue field. -/
theorem purePoly_residueAction {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] (hℓp : ℓ ≠ p)
    {S : Scheme.{0}} {G : AGp S} (hG : G.AbVar) (s : S.pt (res ℚ_[p]))
    (t : S.pt (res (Qpbar p))) (ht : s.map (algebraMap (res ℚ_[p]) (res (Qpbar p))) = t)
    (g : GQp p) (hg : IsGeoFrob g p) (hσ : t.map (residueAction p g).toRingHom = t) :
    ∃ hFin : Module.Finite ℚ_[ℓ] (Tate.V (G.pt t) ℓ),
      letI := hFin
      PurePoly p (-1) (Tate.map ℓ (G.map (residueAction p g).toRingHom hσ)).charpoly := by
  have hp : p.Prime := Fact.out
  have hℓ' : ℓ.Prime := Fact.out
  let : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero (by rw [card_res_qp]; exact hp.ne_zero)
  have hℓ : (ℓ : res ℚ_[p]) ≠ 0 := by
    intro hz
    exact hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ').mp
      ((CharP.cast_eq_zero_iff (res ℚ_[p]) p ℓ).mp hz)).symm
  have hpow (z : res (Qpbar p)) : (residueAction p g z) ^ Nat.card (res ℚ_[p]) = z := by
    rw [card_res_qp p, residueAction_apply]
    exact (isGeoFrob_iff_res.mp hg) z
  simpa only [card_res_qp p] using
    purePoly_geometricTate_at_point hG s t (algebraMap (res ℚ_[p]) (res (Qpbar p))) ht
      ℓ hℓ (residueAction p g).toRingHom hpow hσ

end SectionConjecture.Standard
