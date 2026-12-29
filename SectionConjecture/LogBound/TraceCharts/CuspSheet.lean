import SectionConjecture.LogBound.TraceCharts.TipArrows

/-!
# The cusp point of the original joint row

Trmark 189–211. The room at the second vertex reads the same sheet
as the opening, through the equivalence on the full fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
variable {v₁ v₂ : Σ t, J t}
    (W : a.PairDesk F levels e₀ he₀ v₁ v₂)
    (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (σ₀ : qbar →+* ℂ)

/-- Use the right room over the very same point of the desk. -/
def PairDesk.rightSheet :
    Sol (((σ₀.comp u).comp W.κ).comp W.σ₂) (AtOrder.room a F levels e₀ he₀ v₂).E :=
  ⟨(σ₀.comp u).comp (a.roomMap F levels e₀ he₀ v₂), fun d =>
    congrArg (σ₀.comp u) (RingHom.congr_fun W.section₂ d).symm⟩

/-- At every function of the opened room this is the original
closed evaluation transported through the given isomorphism. -/
theorem PairDesk.rightSheet_read {A : Type} [CommRing A]
    (φ : A ≃+* (AtOrder.room a F levels e₀ he₀ v₂).E) :
    let v := AtOrder.point a F levels e₀ he₀ u v₂
    let δ := (v.toRingHom.comp ((a.line v₂.1).seedRes (he₀ v₂.1) v₂.2)).comp φ.toRingHom
    σ₀.comp δ = (W.rightSheet u σ₀).toRingHom.comp φ.toRingHom := rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
