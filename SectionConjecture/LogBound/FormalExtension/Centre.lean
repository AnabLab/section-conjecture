import SectionConjecture.LogBound.FormalExtension.Presents

/-!
# The formal neighbourhood of the identity

Trperiod 779–815. The augmentation detects the identity in the
chart and makes the addition denominator a unit. This permits
repeated use of the same addition law in the power series ring.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical Vertical.Family InverseChart MvPowerSeries

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} {s : V.Normalized O} {u : σ → O.R} {b : Parameters O.origin u}
  {e : b.J ⊕ Fin n ≃ Fin r} {p q : Fin r → MvPowerSeries T k} {Y Z : V.B (MvPowerSeries T k)}

/-- The closed point of the formal disk, as an algebra homomorphism. -/
def centre : MvPowerSeries T k →ₐ[k] k :=
  ⟨constantCoeff, fun a => constantCoeff_C a⟩

theorem Presents.at_centre (hp : Presents s e p Y) : V.map centre Y = 0 := by
  obtain ⟨x, v, hx, hv, _, _, rfl⟩ := hp
  rw [map_split, show centre.comp x = O.origin from AlgHom.ext hx,
    show centre ∘ v = 0 from funext hv, split_zero]

theorem exists_presents (e : b.J ⊕ Fin n ≃ Fin r)
    {x : O.R →ₐ[k] MvPowerSeries T k} {v : Fin n → MvPowerSeries T k}
    (h : V.map centre (split s x v) = 0) :
    ∃ p, Presents s e p (split s x v) := by
  rw [map_split, ← split_zero s] at h
  obtain ⟨hx, hv⟩ := split_inj s h
  refine ⟨Sum.elim (x ∘ b.coord) v ∘ e.symm, x, v, DFunLike.congr_fun hx,
    congrFun hv, fun i => ?_, fun j => ?_, rfl⟩
  · simp
  · simp

variable {L : Type} [NormedField L] [Algebra k L] (A : Law s L)

theorem regular {x y : O.R →ₐ[k] MvPowerSeries T k}
    (hx : ∀ a, constantCoeff (x a) = O.origin a)
    (hy : ∀ a, constantCoeff (y a) = O.origin a) :
    IsUnit (both (O := O) x y A.den) := by
  rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
  intro h
  let φ := (Algebra.ofId k L).comp (centre (k := k) (T := T))
  have hx' : φ.comp x = O.atZero L := by
    rw [show φ = (Algebra.ofId k L).comp centre from rfl, AlgHom.comp_assoc,
      show centre.comp x = O.origin from AlgHom.ext hx]
    rfl
  have hy' : φ.comp y = O.atZero L := by
    rw [show φ = (Algebra.ofId k L).comp centre from rfl, AlgHom.comp_assoc,
      show centre.comp y = O.origin from AlgHom.ext hy]
    rfl
  apply A.nonzero
  change both (O := O) (O.atZero L) (O.atZero L) A.den = 0
  have he := map_both (O := O) x y φ
  rw [hx', hy'] at he
  rw [← he]
  change algebraMap k L (constantCoeff (both (O := O) x y A.den)) = 0
  rw [h, map_zero]

include A in
theorem Presents.add (hp : Presents s e p Y) (hq : Presents s e q Z) :
    ∃ a, Presents s e a (Y + Z) := by
  have h : V.map centre (Y + Z) = 0 := by rw [map_add, hp.at_centre, hq.at_centre, zero_add]
  obtain ⟨x, v, hx, _, _, _, rfl⟩ := hp
  obtain ⟨y, w, hy, _, _, _, rfl⟩ := hq
  rw [add_split A x y v w (regular A hx hy)] at h ⊢
  exact exists_presents e h

end
end SectionConjecture.LogBound.FormalExtension
