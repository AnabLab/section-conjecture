import SectionConjecture.PartI.LocalCovers
import SectionConjecture.PartI.Defect
import SectionConjecture.Standard.ManinMumford

/-!
# The prime-to-`p` torsion points `𝒯` and `𝒯_b` (#557, item L1)

Draft §2, `intnorms.tex` l.17–28: "Use the finite sets
`𝒯 = {x ∈ X(k̄) : ι(x) is torsion of order prime to p}`,
`𝒯_b = {(x, u) ∈ C_b(k̄) : u is torsion of order prime to p}`.
Finiteness follows from Manin–Mumford [...]. We have `#𝒯_b = M^{2g} #𝒯`, since multiplication by
`p` is bijective on prime-to-`p` torsion."

Points over an extension `L` of `k` are morphisms `Spec L → Y` over `Spec k`. The group law on
`A(L)` is the one on morphisms into the group object `A`, written multiplicatively.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace SectionConjecture.LocalCover

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) (L : Type) [Field L] [Algebra k L]

/-- `𝒯 = {x ∈ X(L) : ι(x) is torsion of order prime to p}` (draft §2 l.18), for `L = k̄`. -/
def torsionPoints (p : ℕ) : Set (SAV.spec k L ⟶ X.baseChange k) :=
  {x | orderOf (x ≫ abelEmbedding 𝒥 z) ≠ 0 ∧ (orderOf (x ≫ abelEmbedding 𝒥 z)).Coprime p}

/-- `𝒯_b = {(x, u) ∈ C_b(L) : u is torsion of order prime to p}` (draft §2 l.19), for `L = k̄`,
where `C_b = X ×_{A,[M p^b]} A`. -/
def coverTorsionPoints (M p b : ℕ) : Set (SAV.spec k L ⟶ level 𝒥 z M p b) :=
  {y | orderOf (y ≫ toJac 𝒥 z _) ≠ 0 ∧ (orderOf (y ≫ toJac 𝒥 z _)).Coprime p}

/-- **`𝒯` is finite** (draft §2 l.20–21). For genus `g ≥ 2` in characteristic zero, only
finitely many points of `X(k̄)` map to torsion points of `A` under the Abel embedding: this is
the Manin–Mumford conjecture, proved by M. Raynaud, *Courbes sur une variété abélienne et points
de torsion*, Invent. Math. 71 (1983), 207–233, Théorème 1. -/
theorem finite_torsionPoints [CharZero k] [IsAlgClosed L] (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (p : ℕ) : (torsionPoints 𝒥 z L p).Finite := by
  refine (Standard.finite_isOfFinOrder_abelJacobi 𝒥.toJacobianData ?_ z L).subset
    fun x hx => orderOf_ne_zero_iff.mp hx.1
  have h : 2 ≤ (WithBot.unbotD 0 𝒥.J.dim).toNat := hg
  generalize 𝒥.J.dim = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => simp at h
  | coe n =>
    induction n using ENat.recTopCoe with
    | top =>
      change 2 ≤ (⊤ : ℕ∞).toNat at h
      simp at h
    | coe m =>
      change 2 ≤ m at h
      exact WithBot.coe_le_coe.mpr (by exact_mod_cast h)

/-- **`#𝒯_b = M^{2g} #𝒯`** (draft §2 l.26–28), for `M` prime to `p`. The map
`(x, u) ↦ x` sends `𝒯_b` onto `𝒯`. Its fibre over `x` is the set of prime-to-`p` torsion `u`
with `[M p^b] u = ι(x)`. As `[p^b]` is bijective on prime-to-`p` torsion and every solution of
`[M] v = w` is prime-to-`p` torsion when `w` is, the fibre is a torsor under `A[M](k̄)`, which has
`M^{2g}` points in characteristic zero. -/
theorem card_coverTorsionPoints [CharZero k] [IsAlgClosed L] {M p : ℕ} [Fact p.Prime]
    (hM : M.Coprime p) (b : ℕ) :
    Nat.card (coverTorsionPoints 𝒥 z L M p b) =
      M ^ (2 * (ofTC 𝒥.J).dimNat) * Nat.card (torsionPoints 𝒥 z L p) := by
  sorry

end SectionConjecture.LocalCover
