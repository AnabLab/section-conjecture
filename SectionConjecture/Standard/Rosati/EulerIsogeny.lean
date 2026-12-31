import SectionConjecture.Standard.Rosati.EulerCover
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Degree
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushBC
import OAI.NumberTheory.Transcendence.MixedTate.AV.Division
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC

/-!
# Euler characteristic under an isogeny

The two projections of the kernel torsor form the self-pullback of an isogeny.
Thus the pullback of its direct image of the structure sheaf is the constant bundle
with fibre the algebra of the scheme-theoretic kernel.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace SectionConjecture.Standard.Rosati

private noncomputable def selfBaseChange {X Y X' Y' : Scheme.{0}} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {a : X' ⟶ X} {b : Y' ⟶ Y} (p : IsPullback a g f b) [IsAffineHom f] :
    ((X.𝒪.self.fwd f).pb b).Equiv (X'.𝒪.self.fwd g) :=
  a.map𝒪.isBC_toMod.fwdBC p X.𝒪.vb_self.fp.qc

variable {k : Type} [Field k]

private theorem free_over_field {M : (Sp k).Mod} {r : ℕ} (hv : M.VBOfRank r) :
    Nonempty (M.Equiv ((Sp k).𝒪.free (Fin r))) := by
  let x : Sp k := IsLocalRing.closedPoint k
  obtain ⟨U, hU, free⟩ := hv x
  have hu : Set.univ ⊆ U := by
    intro y _
    rw [Subsingleton.elim y x]
    exact mem_of_mem_nhds hU
  obtain ⟨g, hg, bg⟩ := free.mono hu
  exact ⟨(ModSh.Equiv.ofBijective hg.hom fun y => bg y trivial).symm⟩

variable {A B : AGp (Sp k)} {f : A ⟶ B}

private theorem free_on_isogeny (hf : AGp.Isogeny f) :
    Nonempty (((A.alg.X.𝒪.self.fwd f.alg.hom).pb f.alg.hom).Equiv
      (A.alg.X.𝒪.free (Fin f.degree))) := by
  have := hf.finite
  have := hf.finite_kernel
  have := hf.flat_kernel
  let K := kernel f
  have h := SFT.isPullback_hom (AGp.isPullback_alg (AGp.torsor_pb (AGp.isKernel_ι f).isPullback))
  rw [AGp.fst_alg] at h
  let i := (selfBaseChange h.flip).trans (selfBaseChange (SFT.prod_pb A.alg K.alg).flip).symm
  have hr : ∀ y, K.alg.π.finrank y = f.degree := by
    intro y
    rw [AGp.Hom.degree, hf.rank_kernel (AGp.isKernel_ι f)]
    exact congrArg _ (Subsingleton.elim ..)
  have hv : (K.alg.X.𝒪.self.fwd K.alg.π).VBOfRank f.degree := by
    simpa using K.alg.X.𝒪.vbOfRank_self.fwd K.alg.π hr
  obtain ⟨e⟩ := free_over_field hv
  exact ⟨i.trans ((e.pb A.alg.π).trans (ModSh.pbFree _ A.alg.π))⟩

/-- The Euler characteristic of any Picard class scales by the full isogeny degree. -/
theorem euler_isogeny [IsProper B.alg.π] (hf : AGp.Isogeny f) (L : B.alg.X.Pic) :
    (f.alg.hom.picMap L).euler A.alg.π = f.degree * L.euler B.alg.π := by
  have := hf.finite
  have := hf.flat
  obtain ⟨e⟩ := free_on_isogeny hf
  obtain ⟨M, rfl⟩ := B.alg.X.pic_surjective L
  have h := euler_cover B.alg.π f.alg.hom hf.degree_pos hf.finrank e M.fp
  rw [f.alg.over, (ModSh.pbLine f.alg.hom M).euler_eq _] at h
  rw [Scheme.Hom.picMap_pic, Scheme.Pic.euler_pic, Scheme.Pic.euler_pic]
  exact h

end SectionConjecture.Standard.Rosati
