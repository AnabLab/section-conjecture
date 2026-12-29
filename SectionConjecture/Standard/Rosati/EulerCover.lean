import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.VB
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Projection
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.PushRank

/-!
# Euler characteristic on a finite flat cover

Suppose the direct image `E` of the structure sheaf becomes free on the cover.
The error in scaling Euler characteristic by the degree then vanishes on every
tensor product with `E`. Tensoring by `E` minus its rank raises the dimension
filtration, so the error vanishes identically. This applies to isogenies even
when the kernel is nonreduced.
-/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh

namespace SectionConjecture.Standard.Rosati

variable {X Y : Scheme.{0}} {d : ℕ}

/-- An additive invariant killed by tensoring with a bundle of positive rank vanishes. -/
private theorem zero_of_tensor [AlgebraicGeometry.IsNoetherian Y] {e : Y.Mod → ℤ}
    (he : DimInvariant e 1) {E : Y.Mod} (hE : E.VBOfRank d) (hd : 0 < d)
    (h : ∀ M : Y.Mod, M.FP → e (E.tensor M) = 0) {n : ℕ} (hn : Order.krullDim Y ≤ n)
    {M : Y.Mod} (hM : M.FP) : e M = 0 := by
  have step (i : ℕ) : DimInvariant e (i + 1) := by
    induction i with
    | zero => exact he
    | succ i ih =>
      refine ⟨he.additive, ?_⟩
      intro N hN hdim
      have hz := (ih.tensDiff hE).zero hN hdim
      rw [tensDiff, h N hN, sub_eq_zero] at hz
      exact (nsmul_right_inj hd.ne').mp (by rw [smul_zero, ← hz])
  exact (step n).zero hM (dimLT_of_krullDim hn M)

variable {k : Type} [Field k] (π : Y ⟶ Sp k) (f : X ⟶ Y) [IsFinite f]

private theorem euler_tensor_fwd_self {M : Y.Mod} (hM : M.FP) :
    ((X.𝒪.self.fwd f).tensor M).euler π = (M.pb f).euler (f ≫ π) := by
  have h := X.𝒪.vb_self.fp.qc
  rw [(projection f h hM.qc).euler_eq π, euler_fwd π (h.tensor (hM.qc.pb f)),
    (tensorLid _).euler_eq _]

/-- Pulling a coherent sheaf up a finite flat cover multiplies Euler characteristic
by the degree if the direct image of the structure sheaf becomes free upstairs. -/
theorem euler_cover [IsProper π] [Flat f] (hd : 0 < d) (hr : ∀ y, f.finrank y = d)
    (hfree : ((X.𝒪.self.fwd f).pb f).Equiv (X.𝒪.free (Fin d)))
    {M : Y.Mod} (hM : M.FP) :
    (M.pb f).euler (f ≫ π) = d * M.euler π := by
  have := π.noetherian_dom
  have hE : (X.𝒪.self.fwd f).VBOfRank d := by simpa using X.𝒪.vbOfRank_self.fwd f hr
  obtain ⟨n, hn⟩ := π.exists_krullDim_le
  rw [← euler_tensor_fwd_self π f hM, ← nsmul_eq_mul, ← sub_eq_zero]
  refine zero_of_tensor ((dimInvariant_euler π).tensDiff hE)
    hE hd ?_ hn hM
  intro N hN
  rw [tensDiff, euler_tensor_fwd_self π f (hE.fp.tensor hN), euler_tensor_fwd_self π f hN,
    ((X.𝒪.self.fwd f).pbTensor N f).euler_eq _, (tensorComm _ _).euler_eq _,
    ((ModSh.Equiv.refl _).tensor hfree).euler_eq _, ((N.pb f).tensorFree (Fin d)).euler_eq _,
    euler_pi _ (fun _ : Fin d => hN.pb f)]
  simp

end SectionConjecture.Standard.Rosati
