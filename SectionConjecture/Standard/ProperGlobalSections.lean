import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBasic
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pi
import OAI.AlgebraicGeometry.FunctionFieldBSD.InfinitesimalLifting.Global
import OAI.AlgebraicGeometry.FunctionFieldBSD.IntersectionTheory.Length
import OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProperFunctionsEq

/-!
# Global functions on a proper reduced connected scheme

Let `X` be a proper, reduced, connected scheme over an algebraically closed field `κ`. Its only
global functions are the constants: `κ → Γ(X, 𝒪_X)` is bijective, so `h⁰(𝒪_X) = 1`, where
`h⁰(𝒪_X)` is openai/math's `ModSh.h` of the free module `RingSh.free 𝒪 Unit` of rank one.

`Γ(X, 𝒪_X)` is a field (openai/math's `ProperFunctions.globalSections_isField`) and finite over
`κ` (`ModSh.FP.finite_sections`, EGA III₁, Théorème 3.2.1), hence equal to `κ`.
-/

noncomputable section

namespace SectionConjecture.Standard

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.Quotients.FiniteDescent.ProperFunctionsEq.Construction

variable {κ : Type} [Field κ] [IsAlgClosed κ] {X : Scheme.{0}} (f : X ⟶ Sp κ) [IsProper f]
  [IsReduced X] [ConnectedSpace X]

/-- The global functions on a proper, reduced, connected scheme `X` over an algebraically
closed field `κ` are the constants: `κ → Γ(X, 𝒪_X)` is bijective. `Γ(X, 𝒪_X)` is a field
(`ProperFunctions.globalSections_isField`) that is finite over `κ` (`ModSh.FP.finite_sections`),
so it is `κ`. -/
theorem spSections_bijective_of_isProper : Function.Bijective f.spSections := by
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : ConnectedSpace (Over.mk f).left := ‹ConnectedSpace X›
  have : IsReduced (Over.mk f).left := ‹IsReduced X›
  have hF : IsField X.𝒪.Sections := MulEquiv.isField
    (ProperFunctions.globalSections_isField (Over.mk f)) X.sectionsEquiv.symm.toMulEquiv
  have := hF.isDomain
  let := f.spSections.toAlgebra
  have hf : f.spSections.Finite := X.𝒪.vb_self.fp.finite_sections f
  exact IsAlgClosed.ringHom_bijective_of_isIntegral _ hf.to_isIntegral

/-- `h⁰(𝒪_X) = 1` for a proper, reduced, connected scheme `X` over an algebraically closed
field, where `𝒪_X` is the free module `RingSh.free 𝒪 Unit` of rank one. -/
theorem h_free_zero_eq_one : (RingSh.free X.𝒪 Unit).h f 0 = 1 := by
  rw [(ModSh.freePi X Unit).h_eq f 0, ModSh.h_pi f (fun _ => X.𝒪.vb_self.fp) 0,
    Fintype.sum_unique, ModSh.h_self_of_spSections f (spSections_bijective_of_isProper f)]

end SectionConjecture.Standard
