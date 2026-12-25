import SectionConjecture.Standard.FiniteKernelInverse
import SectionConjecture.Standard.PoincareReducibility

/-!
# Sections of surjections of abelian varieties up to multiplication

Restricting a surjection to a Poincaré complement of the identity component of
its kernel gives an isogeny. This reduces the construction of a section up to
multiplication to the finite-kernel case in arbitrary characteristic.
-/

open SAV

namespace SectionConjecture.Standard

open AV

/-- A represented surjection on rational points over an algebraically closed field
has a represented right inverse up to multiplication by a positive integer.
This is the surjective case of the factorization used in draft Lemma 4.1
(`splitlocal.tex`, lines 145–167). -/
theorem exists_rightInverse_nsmul_of_surjective {k : Type} [Field k] [IsAlgClosed k]
    {A Q : AbVar k} {f : A.Point k →+ Q.Point k} (hf : Represented f)
    (hsurj : Function.Surjective f) :
    ∃ (d : ℕ) (g : Q.Point k →+ A.Point k), 0 < d ∧ Represented g ∧ ∀ y, f (g y) = d • y := by
  obtain ⟨K, hK, n, hn, hnK⟩ := exists_kernel_identityComponent hf
  obtain ⟨D, hsum, hfin⟩ := exists_poincare_complement K
  have hi : Represented (D.embed (K := k)) := ⟨D.varietyInclusion, fun _ => rfl⟩
  have hsurjD : Function.Surjective (f.comp D.embed) := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨b, hb, c, hc, rfl⟩ := hsum x
    obtain ⟨z, rfl⟩ := (D.range_embed c).mpr hc
    exact ⟨z, by rw [AddMonoidHom.comp_apply, map_add, hK b hb, zero_add]⟩
  have hker : {x : D.variety.Point k | f (D.embed x) = 0}.Finite := by
    let S : AddSubgroup (A.Point k) := K.points ⊓ D.points
    have : Finite S := hfin.to_subtype
    have hmn : 0 < Nat.card S * n := Nat.mul_pos Nat.card_pos hn
    have htors : {x : D.variety.Point k | (Nat.card S * n) • x = 0}.Finite :=
      Set.finite_coe_iff.mp (finite_nsmul_eq_zero D.variety k hmn)
    refine htors.subset fun x hx => D.embed_injective ?_
    have hxD : D.embed x ∈ D.points := (D.range_embed _).mp ⟨x, rfl⟩
    have hxS : n • D.embed x ∈ S := ⟨hnK _ hx, D.points.nsmul_mem hxD n⟩
    rw [map_nsmul, map_zero, mul_smul]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (S.addOrderOf_dvd_natCard hxS)
  obtain ⟨d, u, hd, hu, hdu⟩ :=
    exists_rightInverse_nsmul_of_finite_kernel (hf.comp hi) hsurjD hker
  exact ⟨d, D.embed.comp u, hd, hi.comp hu, hdu⟩

end SectionConjecture.Standard
