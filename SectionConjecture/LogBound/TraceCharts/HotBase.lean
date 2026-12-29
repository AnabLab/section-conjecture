import SectionConjecture.LogBound.TraceCharts.TipArrows

/-!
# The ordered face on the ordinary and cusp desk

Trmark 189–211. The left tip is ordinary. On the right we only use
the inclusion of the central ring, which also applies at the cusp.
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
  [Nontrivial (C.P.Cover B.ring)]
variable {v₁ v₂ : Σ t, J t}
  (hc : (a.line v₁.1).M.centre v₁.2 ∉ (a.line v₁.1).M.line.holes)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- Compare the two actual maps on the entire coordinate ring of
a face. Agreement in the spread suffices for the desk. -/
theorem tip_cusp_face {X : Type} [CommRing X]
    (left : X →+* (a.line v₁.1).M.D.R) (right : X →+* (a.line v₂.1).M.D.R)
    (agree : (a.line v₁.1).M.D.toSpread.comp left =
      (a.line v₂.1).M.D.toSpread.comp right) :
    ((algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)).comp right =
      ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc).comp
        ((a.line v₁.1).cage.baseHom.ψ.comp left) := by
  have common := deskInl_comp_eq (a := a) left right agree
  have h := actualDesk_tipBase_base (F := F) (levels := levels)
    (e₀ := e₀) (he₀ := he₀) (v₁ := v₁) (v₂ := v₂) hc
  exact RingHom.ext fun z =>
    (congrArg (algebraMap _ (a.Desk v₁ v₂)) (RingHom.congr_fun common z).symm).trans
      (RingHom.congr_fun h (left z)).symm

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)] in
/-- Restrict the common point of the cover, keeping the right-hand
seed of this desk. -/
theorem desk_seed_point (x : C.P.Cover B.ring →+* ℂ) :
    (x.comp (a.deskMap F levels v₁ v₂)).comp
      ((algebraMap _ (a.Desk v₁ v₂)).comp (a.deskInr v₁.1 v₂.1)) =
    x.comp (a.coverBase v₂.1) :=
  RingHom.ext fun y => congrArg x
    (deskMap_algebraMap (F := F) (levels := levels) v₁ v₂ (a.deskInr v₁.1 v₂.1 y))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
