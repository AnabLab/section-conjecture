import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Descent from a finite module by the first jets of the inclusion
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Adjoint

/-- For a finite normalization M of an affine curve, take N to be the image
of its coordinate ring. Agreement of the two branch values is tested in
the closed fibres, and transversality is tested on their first jets. -/
theorem affine_jet_descent {A M : Type} [CommRing A] [IsNoetherianRing A]
    [AddCommGroup M] [Module A M] [Module.Finite A M] (N : Submodule A M) (x : M)
    (value : ∀ m : Ideal A, m.IsMaximal → x ∈ N ⊔ m • (⊤ : Submodule A M))
    (jet : ∀ m : Ideal A, m.IsMaximal →
      m • (⊤ : Submodule A M) ≤ N ⊔ m • (m • (⊤ : Submodule A M))) :
    x ∈ N := by
  by_contra hx
  let I : Ideal A := N.comap (LinearMap.toSpanSingleton A M x)
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    exact hx (by simpa [I] using h1)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  have hfg : (m • (⊤ : Submodule A M)).FG := IsNoetherian.noetherian _
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup hfg le_rfl (jet m hm)
  have hrx : r • x ∈ N := by
    obtain ⟨n, hn, p, hp, rfl⟩ := Submodule.mem_sup.mp (value m hm)
    rw [smul_add]
    exact N.add_mem (N.smul_mem r hn) (hr (Submodule.smul_mem_pointwise_smul p r _ hp))
  have hrm : r ∈ m := hIm (by simpa [I] using hrx)
  apply hm.ne_top
  rw [Ideal.eq_top_iff_one]
  simpa using m.sub_mem hrm hr1

end SectionConjecture.LogBound.PlaneAnchor.Adjoint
