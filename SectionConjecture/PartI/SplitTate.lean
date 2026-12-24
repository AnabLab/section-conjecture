import SectionConjecture.PartI.SplitLocal
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.TateRank

/-!
# The Tate module and its quotient by the connected part

In draft §4, `splitlocal.tex` l.14–23, the connected–étale sequence identifies the quotient
of the Tate module by the kernel of reduction with the Tate module of the geometric special
fibre. The generic Tate module has rank twice the dimension of the abelian variety. These
ranks enter the application of Proposition 4.4 in §5, `splitglobal.tex` l.502–508.
-/

noncomputable section

open TauCeti SectionConjecture

namespace SAV.AbVar

variable {k : Type} [Field k] (A : SAV.AbVar k)
  (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime]

section CharZero

variable [CharZero k]

/-- The Tate module of an abelian variety in characteristic zero is free over `ℤ_p`. -/
theorem free_tateModule : Module.Free ℤ_[p] (TateModule p (A.Point Ω)) :=
  TateModule.free_of_natCard (Standard.card_tateModuleLevel_eq A Ω p)

/-- The Tate module of an abelian variety in characteristic zero is finitely generated. -/
theorem finite_tateModule : Module.Finite ℤ_[p] (TateModule p (A.Point Ω)) :=
  TateModule.finite_of_natCard (Standard.card_tateModuleLevel_eq A Ω p)

/-- The Tate module of an abelian variety in characteristic zero has rank twice its dimension. -/
theorem finrank_tateModule : Module.finrank ℤ_[p] (TateModule p (A.Point Ω)) = 2 * A.dimNat :=
  TateModule.finrank_eq_of_natCard (Standard.card_tateModuleLevel_eq A Ω p)

end CharZero

namespace GoodModel

variable {A Ω} {O : ValuationSubring k} (𝒜 : A.GoodModel O) {W : ValuationSubring Ω}
  (hW : W.comap (algebraMap k Ω) = O)

private def quotientConnectedTateEquiv :
    (TateModule p (A.Point Ω) ⧸ 𝒜.connectedTate hW p) ≃ₗ[ℤ_[p]] 𝒜.SpecialTate hW p :=
  (𝒜.tateReduction hW p).quotKerEquivOfSurjective (Standard.tateReduction_surjective 𝒜 hW p)

/-- The quotient of the Tate module by the kernel of reduction is torsion-free. -/
theorem isTorsionFree_quotient_connectedTate :
    Module.IsTorsionFree ℤ_[p] (TateModule p (A.Point Ω) ⧸ 𝒜.connectedTate hW p) := by
  let e := quotientConnectedTateEquiv p 𝒜 hW
  have := Standard.free_specialTate 𝒜 hW p
  exact e.injective.moduleIsTorsionFree e (fun r x => e.map_smul r x)

/-- The Tate module modulo the connected part has rank the `p`-rank of the special fibre. -/
theorem finrank_quotient_connectedTate :
    Module.finrank ℤ_[p] (TateModule p (A.Point Ω) ⧸ 𝒜.connectedTate hW p) = 𝒜.pRank p :=
  (quotientConnectedTateEquiv p 𝒜 hW).finrank_eq.trans (Standard.finrank_specialTate 𝒜 hW p)

end GoodModel

end SAV.AbVar

namespace SectionConjecture.SplitLocal

open LocalCover

variable {k : Type} [Field k] {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem)
  (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime]

section CharZero

variable [CharZero k]

/-- The Tate module `T` in draft §4 is free over `ℤ_p`. -/
theorem free_tate : Module.Free ℤ_[p] (tate 𝒥 Ω p) :=
  (ofTC 𝒥.J).free_tateModule Ω p

/-- The Tate module `T` in draft §4 is finitely generated over `ℤ_p`. -/
theorem finite_tate : Module.Finite ℤ_[p] (tate 𝒥 Ω p) :=
  (ofTC 𝒥.J).finite_tateModule Ω p

/-- The rank of `T` is twice the dimension of the Jacobian. -/
theorem finrank_tate : Module.finrank ℤ_[p] (tate 𝒥 Ω p) = 2 * (ofTC 𝒥.J).dimNat :=
  (ofTC 𝒥.J).finrank_tateModule Ω p

end CharZero

variable {Ω} (z : X.Point k) {O : ValuationSubring k} (𝒢 : GoodModels 𝒥 z O)
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)

/-- The quotient `T/L` in the connected–étale sequence of draft §4 is torsion-free. -/
theorem isTorsionFree_quotient_connected :
    Module.IsTorsionFree ℤ_[p] (tate 𝒥 Ω p ⧸ connected 𝒥 z 𝒢 hV p) :=
  𝒢.jac.isTorsionFree_quotient_connectedTate p hV

/-- The quotient `T/L` in draft §4 has rank the `p`-rank of the reduction. -/
theorem finrank_quotient_connected :
    Module.finrank ℤ_[p] (tate 𝒥 Ω p ⧸ connected 𝒥 z 𝒢 hV p) = 𝒢.jac.pRank p :=
  𝒢.jac.finrank_quotient_connectedTate p hV

/-- The rank of the connected part is `2g − f` (draft §4, `splitlocal.tex` l.14–23). -/
theorem finrank_connected [CharZero k] :
    Module.finrank ℤ_[p] (connected 𝒥 z 𝒢 hV p) = 2 * (ofTC 𝒥.J).dimNat - 𝒢.jac.pRank p := by
  rw [← finrank_tate 𝒥 Ω p, ← Standard.finrank_connectedTate_add_pRank 𝒢.jac hV p,
    Nat.add_sub_cancel]

end SectionConjecture.SplitLocal
