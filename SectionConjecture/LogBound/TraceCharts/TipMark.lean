import SectionConjecture.LogBound.TraceCharts.TipArrows
import SectionConjecture.LogBound.MarkedCharts.OrderedHall

/-!
# The horizontal mark on the same desk as the cusp

Trmark 189–211. Choose the ordinary mark over the joint point,
then evaluate the section at its lift through the horizontal pass.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry

private theorem cage_mark {H : Hall} (C : Cage H) (x : C.W.A →+* ℂ)
    (q : H.Pt) (base : x.comp C.baseHom.ψ = q.toRingHom) :
    ∃ s : C.W.Mark, x = (C.W.loc s).toRingHom := by
  have scalar (r : H.E) : x (algebraMap H.E C.B r) = algebraMap H.E ℂ r := by
    rw [IsScalarTower.algebraMap_apply H.E H.A C.B]
    exact (RingHom.congr_fun base (algebraMap H.E H.A r)).trans (q.commutes r)
  obtain ⟨s, hs⟩ := C.W.mark_properties.2.1 (⟨x, scalar⟩ : C.W.Pt)
  exact ⟨s, congrArg Sol.toRingHom hs.symm⟩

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
/-- With the two vertices already fixed, use the mark over the actual
first projection. Its lift to the source hall reads the prescribed row. -/
theorem desk_tip_mark (x : C.P.Cover B.ring →+* ℂ)
    (ground : ∀ a : k, (x.comp (C.P.fromSpread B.ring)) (B.spreadChart (MvPolynomial.C a)) = σ a)
    {H₀ : Hall} (f : Pass (a.line v₁.1).cage.W H₀)
    (g : H₀.A →+* (a.line v₁.1).M.D.R)
    (pass : f.ψ = (a.line v₁.1).cage.baseHom.ψ.comp g)
    (δ : H₀.A →+* B.ring) (read : (a.line v₁.1).M.D.toSpread.comp g = δ) :
    ∃ s₁ : (a.line v₁.1).cage.W.Mark,
      (x.comp (a.deskMap F levels v₁ v₂)).comp
          ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc) =
        ((a.line v₁.1).cage.W.loc s₁).toRingHom ∧
      H₀.eval (f.lift s₁) = (x.comp (C.P.fromSpread B.ring)).comp δ := by
  let R := a.line v₁.1
  let χ := x.comp (C.P.fromSpread B.ring)
  let u := x.comp (a.deskMap F levels v₁ v₂)
  let y := u.comp ((a.actualDesk F levels e₀ he₀ v₁ v₂).tipBase hc)
  have base : y.comp R.cage.baseHom.ψ = χ.comp R.M.D.toSpread := by
    have h := actualDesk_tipBase_base (F := F) (levels := levels)
      (e₀ := e₀) (he₀ := he₀) (v₁ := v₁) (v₂ := v₂) hc
    exact RingHom.ext fun t => (congrArg u (RingHom.congr_fun h t)).trans
      (congrArg x (deskMap_algebraMap (F := F) (levels := levels) v₁ v₂ (a.deskInl v₁.1 v₂.1 t)))
  let q : R.hall.Pt := ⟨χ.comp R.M.D.toSpread, fun r =>
    (R.M.D.orderedHall σ χ ground).a.commutes r⟩
  obtain ⟨s₁, hs₁⟩ := cage_mark R.cage y q base
  refine ⟨s₁, hs₁, ?_⟩
  rw [f.eval_lift, pass]
  exact RingHom.ext fun t => (RingHom.congr_fun hs₁.symm (R.cage.baseHom.ψ (g t))).trans
    ((RingHom.congr_fun base (g t)).trans (congrArg χ (RingHom.congr_fun read t)))

end SeedLines
end SectionConjecture.LogBound.TraceCharts
