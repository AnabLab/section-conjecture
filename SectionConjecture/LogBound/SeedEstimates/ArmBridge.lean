import SectionConjecture.LogBound.SeedEstimates.UnitSquare
import OAI.AlgebraicGeometry.ZilberPink.Transport.BoundaryRays

/-!
# Extend the punctured formula across the whole passive chart

Trmark 155–174 and 187–220. At the face use the given horizontal
point in the principal open. On the punctured edge use the actual
map of the detector arm. A function invertible in both tests extends
as a unit, so the chart does not have to be shrunk for each level.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Tangent Transport

variable {R W : Type} [CommRing R] [CommRing W] {E : Edge R W}
    {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ι : Type} [Finite ι]
    (B : BoundaryPair K ι) (d : ℕ+)


/-- It is enough to test invertibility on the punctured chart and
modulo the radial parameter. Compare AlgebraicCap's shade argument. -/
theorem unit_of_residue {y z : E.A} (hy : IsUnit y)
    (eq : Ideal.Quotient.mk (Ideal.span {E.t}) z = Ideal.Quotient.mk _ y)
    (hz : IsUnit (E.loc z)) : IsUnit z := by
  let := E.loc.toAlgebra
  have : IsLocalization.Away E.t W := E.away
  obtain ⟨n, hn⟩ := (IsLocalization.Away.algebraMap_isUnit_iff E.t
    (S := W) (y := z)).mp hz
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hy
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have cop : IsCoprime z E.t := by
    refine ⟨u, -(u * v), ?_⟩
    rw [sub_eq_iff_eq_add.mp hv]
    linear_combination hu
  exact cop.pow_right.isUnit_of_dvd hn

omit [FiniteDimensional ℚ K] [Finite ι] in
private theorem values {A : Type} [CommRing A] (P : Plain K ι)
    (x : ι → E.A) (k : K →+* E.A) (π : E.A →+* A) (g : P.A →+* A)
    (hs : ∀ c, π (k c) = g (algebraMap K P.A c))
    (hx : ∀ i, π (x i) = g (P.X i)) :
    π (P.poly.eval₂ k x) = g (P.alg P.poly) := by
  have e : π.comp (MvPolynomial.eval₂Hom k x) = g.comp P.alg.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, hs]
      exact congrArg g (P.alg.commutes c).symm
    · change π (MvPolynomial.eval₂ k x (MvPolynomial.X i)) = g (P.X i)
      rw [MvPolynomial.eval₂_X, hx]
  exact RingHom.congr_fun e P.poly

omit [FiniteDimensional ℚ K] [Finite ι] in
private theorem across (P : Plain K ι) (x : ι → E.A)
    (f : P.A →+* E.A) (g : P.A →+* W)
    (hs : ∀ c, E.loc (f (algebraMap K P.A c)) = g (algebraMap K P.A c))
    (hx : ∀ i, E.loc (x i) = g (P.X i))
    (eq : ∀ i, Ideal.Quotient.mk (Ideal.span {E.t}) (x i) =
      Ideal.Quotient.mk _ (f (P.X i))) :
    ∃ a : P.A →+* E.A, E.loc.comp a = g ∧ E.base.comp a = E.base.comp f ∧
      ∀ i, a (P.X i) = x i := by
  let k := f.comp (algebraMap K P.A)
  let q := Ideal.Quotient.mk (Ideal.span {E.t})
  have unit : IsUnit (P.poly.eval₂ k x) := by
    apply unit_of_residue (E := E) (P.unit.map f)
    · exact values P x k q (q.comp f) (fun _ => rfl) eq
    · rw [values P x k E.loc g hs hx]
      exact P.unit.map _
  refine ⟨P.lift k x unit, P.ext_ring (fun c => ?_) (fun i => ?_),
    P.ext_ring (fun c => ?_) (fun i => ?_), P.lift_X k x unit⟩
  · rw [RingHom.comp_apply, P.lift_base]
    exact hs c
  · rw [RingHom.comp_apply, P.lift_X, hx]
  · rw [RingHom.comp_apply, P.lift_base]
    rfl
  · rw [RingHom.comp_apply, P.lift_X, RingHom.comp_apply]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (eq i))
    rw [sub_eq_iff_eq_add.mp hv, map_add, map_mul, E.zero, zero_mul, zero_add]

open Polynomial

/-- A polynomial in the common power whose denominator test holds on
the punctured chart already gives a unit over the origin. -/
theorem unit_of_polynomial {F : Type} [Field F] (k : F →+* E.A)
    (p : F[X]) (zero : p.eval 0 ≠ 0)
    (off : IsUnit (E.loc (p.eval₂ k (E.t ^ d.val)))) :
    IsUnit (p.eval₂ k (E.t ^ d.val)) := by
  refine unit_of_residue (E := E) (zero.isUnit.map k) ?_ off
  let q := Ideal.Quotient.mk (Ideal.span {E.t})
  have ht : q E.t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  change q _ = q _
  rw [hom_eval₂, map_pow, ht, zero_pow d.pos.ne']
  rw [show q (k (p.eval 0)) = (q.comp k) (p.eval 0) by rfl, ← eval₂_at_apply,
    map_zero]

/-- The radial powers and the normalized unit are fixed at the ring
level before choosing any of the rays on the two sides. -/
theorem bridge (base : B.face.A →+* E.A) (leg : B.open.A →+* W)
    (H : Option ι → E.A)
    (hs : ∀ c : K, E.loc (base (algebraMap K B.face.A c)) = leg (algebraMap K B.open.A c))
    (hx : ∀ i, leg (B.open.X i) = E.loc (splice (base ∘ B.face.X) (E.t ^ d.val) i +
      (E.t ^ d.val)^2 * H i)) :
    ∃ sq : UnitSquare E B.edge, sq.e = d.val ∧ sq.face = E.base.comp base ∧
      sq.openMap = leg ∧ ∀ i, sq.ambient (B.X i) =
        splice (base ∘ B.face.X) (E.t ^ d.val) i + (E.t ^ d.val)^2 * H i := by
  let x (i) := splice (base ∘ B.face.X) (E.t ^ d.val) i + (E.t ^ d.val)^2 * H i
  let q := Ideal.Quotient.mk (Ideal.span {E.t})
  have ht : q E.t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr dvd_rfl)
  have start (i) : q (x i) = q (base (B.base.ψ (B.X i))) := by
    rw [B.base_X]
    cases i <;> simp [x, splice, ht, zero_pow d.pos.ne']
  obtain ⟨a, ho, hb, ha⟩ := across (E := E) B.toPlain x (base.comp B.base.ψ)
    (leg.comp B.loc.ψ) (fun c => by
      simp only [RingHom.comp_apply, B.base.comm, B.loc.comm]
      exact hs c) (fun i => by rw [RingHom.comp_apply, B.loc_X]; exact (hx i).symm) start
  let u := 1 + E.t ^ d.val * H none
  have power : a B.edge.t = E.t ^ d.val * u := by
    change a (B.X none) = _
    rw [ha]
    dsimp [x, splice, u]
    ring
  have unit : IsUnit u := by
    apply unit_of_residue (E := E) isUnit_one
    · change q u = q 1
      simp [u, ht, zero_pow d.pos.ne']
    · have hw := B.edge.loc_unit.map leg
      change IsUnit ((leg.comp B.loc.ψ) B.edge.t) at hw
      rw [← ho, RingHom.comp_apply, power, map_mul] at hw
      exact isUnit_of_dvd_unit (dvd_mul_left _ _) hw
  have one : E.base unit.unit = 1 := by
    rw [IsUnit.unit_spec]
    simp [u, E.zero, zero_pow d.pos.ne']
  exact ⟨⟨a, E.base.comp base, leg, d.val, d.pos, unit.unit, one, power, hb.symm,
    ho.symm⟩, rfl, rfl, rfl, ha⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep
