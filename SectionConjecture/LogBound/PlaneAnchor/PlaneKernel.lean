import SectionConjecture.LogBound.PlaneAnchor.PlaneGenerators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The exact equation on a cartesian plane chart
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneTest

open AlgebraicGeometry MvPolynomial

/-- The single defining relation base changes along with the coordinates.
The coefficient homomorphism need not be flat. -/
theorem plane_kernel {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {V : SchFT R} [IsAffine V.X] {Y : SchFT S} (b : SFT.Cart (Sp.map φ) Y V)
    (x y : Γ(V.X, ⊤)) (F : MvPolynomial (Fin 2) R)
    (gen : Function.Surjective (eval₂Hom (Sp.adj V.π) ![x, y]))
    (rel : RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y]) = Ideal.span {F}) :
    RingHom.ker (eval₂Hom (Sp.adj Y.π) ![b.hom.appTop.hom x, b.hom.appTop.hom y]) =
      Ideal.span {MvPolynomial.map φ F} := by
  let f := eval₂Hom (Sp.adj V.π) ![x, y]
  let g := eval₂Hom (Sp.adj Y.π) ![b.hom.appTop.hom x, b.hom.appTop.hom y]
  have hφ : b.hom.appTop.hom.comp (Sp.adj V.π) = (Sp.adj Y.π).comp φ := by
    ext r
    change b.hom.appTop (Sp.adj V.π r) = Sp.adj Y.π (φ r)
    rw [← Sp.adj_comp, b.pb.w, Sp.adj_comp_map]
  have heval (p : MvPolynomial (Fin 2) R) :
      g (MvPolynomial.map φ p) = b.hom.appTop.hom (f p) := by
    dsimp only [f, g]
    rw [MvPolynomial.eval₂Hom_map_hom, MvPolynomial.map_eval₂Hom, hφ]
    apply MvPolynomial.eval₂Hom_congr rfl ?_ rfl
    funext i
    fin_cases i <;> rfl
  have hF : f F = 0 := by
    apply RingHom.mem_ker.mp
    change F ∈ RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y])
    rw [rel]
    exact Ideal.subset_span (Set.mem_singleton F)
  change RingHom.ker g = _
  apply le_antisymm
  · let I := Ideal.span {MvPolynomial.map φ F}
    let q := Ideal.Quotient.mk I
    let k : MvPolynomial (Fin 2) R →+* MvPolynomial (Fin 2) S ⧸ I :=
      q.comp (MvPolynomial.map φ)
    have hker : RingHom.ker f ≤ RingHom.ker k := by
      change RingHom.ker (eval₂Hom (Sp.adj V.π) ![x, y]) ≤ RingHom.ker k
      rw [rel, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    let e : Γ(V.X, ⊤) →+* MvPolynomial (Fin 2) S ⧸ I := f.liftOfSurjective gen ⟨k, hker⟩
    have he (p : MvPolynomial (Fin 2) R) : e (f p) = q (MvPolynomial.map φ p) :=
      RingHom.liftOfSurjective_comp_apply f gen ⟨k, hker⟩ p
    let c : Γ(Sp S, ⊤) →+* MvPolynomial (Fin 2) S ⧸ I :=
      (q.comp MvPolynomial.C).comp Sp.global.symm.toRingHom
    have hw : e.comp V.π.appTop.hom = c.comp (Sp.map φ).appTop.hom := by
      refine RingHom.ext fun t => ?_
      obtain ⟨r, rfl⟩ := Sp.global.surjective t
      have h1 := he (MvPolynomial.C r)
      rw [MvPolynomial.map_C] at h1
      rw [RingHom.comp_apply, RingHom.comp_apply, Sp.appTop_map_global]
      change e (Sp.adj V.π r) = q (MvPolynomial.C (Sp.global.symm (Sp.global (φ r))))
      rw [RingEquiv.symm_apply_apply, ← h1]
      dsimp only [f]
      rw [eval₂Hom_C]
    have hP := isPushout_appTop_of_isPullback b.pb
    let D := hP.desc (CommRingCat.ofHom e) (CommRingCat.ofHom (R := Γ(Sp S, ⊤)) c)
      (CommRingCat.hom_ext hw)
    have hinl : D.hom.comp b.hom.appTop.hom = e :=
      congrArg CommRingCat.Hom.hom (hP.inl_desc _ _ (CommRingCat.hom_ext hw))
    have hinr : D.hom.comp Y.π.appTop.hom = c :=
      congrArg CommRingCat.Hom.hom (hP.inr_desc _ _ (CommRingCat.hom_ext hw))
    have hD : D.hom.comp g = q := by
      apply MvPolynomial.ringHom_ext
      · intro s
        rw [RingHom.comp_apply]
        dsimp only [g]
        rw [eval₂Hom_C, Sp.adj_apply, ← RingHom.comp_apply, hinr]
        change q (MvPolynomial.C (Sp.global.symm (Sp.global s))) = q (MvPolynomial.C s)
        rw [RingEquiv.symm_apply_apply]
      · intro i
        have h3 := he (MvPolynomial.X i)
        rw [MvPolynomial.map_X] at h3
        rw [← h3, RingHom.comp_apply]
        dsimp only [f, g]
        rw [eval₂Hom_X', eval₂Hom_X']
        have hi : ![b.hom.appTop.hom x, b.hom.appTop.hom y] i =
            b.hom.appTop.hom (![x, y] i) := by
          fin_cases i <;> rfl
        rw [hi, ← RingHom.comp_apply, hinl]
    intro p hp
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change q p = 0
    rw [← hD, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]
  · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, heval, hF, map_zero]

end SectionConjecture.LogBound.PlaneTest
