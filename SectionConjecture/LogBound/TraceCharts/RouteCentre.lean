import SectionConjecture.LogBound.TraceCharts.FittedRoutes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.FrameProof
import OAI.NumberTheory.Transcendence.Shared.QbarEmbedding

/-!
# Algebraic centres for all routes and levels

Choose an embedding of the ground field into the algebraic numbers
before varying the complex embedding. A lift of the origin now gives
the centre at every level. All paths through this lift are fitted, with
the same algebraic markings available at every compatible embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts.OverSpread

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts MovingGates

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {S : Bottom} {W : Coords S} {C : D.OnCover s z σ}
  (X : OverSpread S W C) (χ : k →+* qbar)
  (x : Sol C.P.zeroPoint (C.P.Cover B.ring))

/-- Evaluate the bottom at one lift of the origin. -/
def atLift : S.A →+* qbar := (χ.comp x.toRingHom).comp X.base

theorem atLift_centred : W.Centred (X.atLift χ x) := by
  simp [Coords.Centred, atLift, X.base_sigma]

theorem atLift_centre (j : J) :
    X.atLift χ x (X.centre j) = χ (C.P.fibreEquiv B.ring x (C.w j)) := by
  rw [atLift, RingHom.comp_apply, X.base_centre]
  rfl

theorem atLift_edge (i : I) :
    X.atLift χ x (X.centre (D.edge i).1) ≠ X.atLift χ x (X.centre (D.edge i).2) := by
  rw [X.atLift_centre, X.atLift_centre, Ne, χ.injective.eq_iff,
    ← sub_eq_zero, ← map_sub]
  exact ((C.edge i).map x.toRingHom).ne_zero

theorem atLift_comp {τ : qbar →+* ℂ} (hτ : τ.comp χ = σ) :
    τ.comp (X.atLift χ x) = (σ.comp x.toRingHom).comp X.base := by
  rw [atLift, ← RingHom.comp_assoc, ← RingHom.comp_assoc, hτ]

variable (hc : S.c ∈ S.C.holes) {A : Type} [Group A] [Fintype A]
  (F : Torsor S.C.B A) (hr : Reduces 2 F S.F₀)

/-- Install the supplied frame torsor above the given bottom torsor,
with the root order determined by the group alone. -/
def levelAt : MarkedChart S where
  q := X.atLift χ x
  clear i hi h := sub_ne_zero.mp <| by
    rw [← map_sub]
    exact ((S.C.sep _ hc _ hi h).map (X.atLift χ x)).ne_zero
  G := A
  F := F
  reduces := hr
  e := ⟨Nat.card A, Nat.card_pos⟩
  pitch _ := dvd_rfl
  frame := (Jet.DiagonalFrame.of_prerequisites.diag F).some

theorem levelAt_comp {τ : qbar →+* ℂ} (hτ : τ.comp χ = σ) :
    τ.comp (X.levelAt χ x hc F hr).q = (σ.comp x.toRingHom).comp X.base :=
  X.atLift_comp χ x hτ

theorem levelAt_fit [CharZero k] {Y : Type} {l : ℕ}
    (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Y) :
    (X.route j shear).Fit (X.levelAt χ x hc F hr) := by
  obtain ⟨τ, hτ⟩ := exists_embedding_comp k χ σ
  exact X.route_fit _ τ (X.levelAt_comp χ x hc F hr hτ) _ _

end SectionConjecture.LogBound.TraceCharts.OverSpread
