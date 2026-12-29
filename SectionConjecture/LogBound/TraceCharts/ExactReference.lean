import SectionConjecture.LogBound.TraceCharts.LiftSpread
import SectionConjecture.LogBound.TraceCharts.ReferenceTuple

/-!
# A joint ticket retaining every prescribed room point

Trmark 197–211 and 309–315. Each endpoint uses its chosen frame, including
the limiting frame at a cusp. An arbitrary étale path in `lift_reference`
preserves the incidence readings but can move the individual sheets.
Here the original mark is over the given embedding. Use the inverse of
that embedding's path so that evaluation restores every sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open scoped TensorProduct

open OAI.NumberTheory.Transcendence.OverPoint AlgebraicGeometry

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
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀
local notation "tower" => AtOrder.joint a F levels e₀ he₀

set_option maxHeartbeats 400000 in
/-- Lift the tuple itself at the original mark. The first equality
identifies every frame after applying `σ₀`. The second conclusion
still applies to incidences chosen after the ticket. -/
theorem lift_at_mark (origin : Sol C.P.zeroPoint (C.P.Cover B.ring))
    (embedding : k →+* qbar) (σ₀ : qbar →+* ℂ) (hσ : σ₀.comp embedding = σ)
    (t : Sol (markAtFibre a F levels origin) (AtSpread.T a F levels e₀ he₀)) :
    ∃ u₀ : Sol (embedding.comp origin.toRingHom) (tower),
      (σ₀.comp u₀.toRingHom).comp (spread).φ = t.toRingHom ∧
      ∀ α : SpreadIncidence (spread), α.inc.read u₀.toRingHom =
        RoomPoints.coordAt α.inc.base α.inc.coord (t.toRingHom.comp α.θ) := by
  let Js := AtSpread.jointSpread a F levels e₀ he₀
  let ω : Js.W →+* C.P.Cover B.ring := AtSpread.toCover a F levels
  let x := embedding.comp origin.toRingHom
  let t₀ : Js.T →+* ℂ := t.toRingHom
  let w := t₀.comp (algebraMap Js.W Js.T)
  have he : σ₀.comp (ofRing (x.comp ω)).rv = (ofRing w).rv := by
    rw [rv_ofRing, rv_ofRing]
    exact RingHom.ext fun b =>
      (RingHom.congr_fun hσ (origin (ω b))).trans (t.commutes b).symm
  let e : EtEmbedding (ofRing (x.comp ω)) (ofRing w) := EtEmbedding.ofRing σ₀ he
  let γ := e.path.symm
  let t₁ := γ.trSol (RoomPoints.point t₀)
  have keep (a : Js.T) : σ₀ (t₁ a) = t₀ a := by
    change e.hom (t₁ a) = _
    rw [← e.path_trSol]
    simp only [t₁, γ, Site.FPath.trSol_symm, Equiv.apply_symm_apply]
    rfl
  let p : Sol (x.comp ω) Js.T :=
    ⟨t₁.toRingHom, fun w =>
      (t₁.commutes w).trans (RingHom.congr_fun (rv_ofRing (x.comp ω)) w)⟩
  obtain ⟨u₀, hu⟩ := PiBase.lift_map (AtSpread.toCover a F levels)
    (AtSpread.sheetToCover a F levels e₀ he₀)
    (AtSpread.sheetToCover_algebraMap a F levels e₀ he₀) x
    (fun v => SheetAlgebras.lift_sheetMap _ (AtSpread.clearW a v) (a.clear F levels v)
      (AtSpread.toCover a F levels) (AtSpread.toCover_lineBase a F levels v.1) x) p
  have pull : u₀.toRingHom.comp Js.φ = t₁.toRingHom := hu
  refine ⟨u₀, ?_, fun α => ?_⟩
  · rw [RingHom.comp_assoc, pull]
    exact RingHom.ext fun a => keep a
  rw [α.read_eq]
  change α.readT (u₀.toRingHom.comp Js.φ) = _
  rw [pull]
  exact RoomPoints.coordAt_trSol α.inc.invariant α.θ α.τ
    α.θ_base γ (RoomPoints.point t₀)

/-- Evaluation at the lifted ticket gives the chosen point of each
room separately. In particular this keeps the sheet used at the cusp. -/
theorem frame_at_mark {u₀ : (tower) →+* qbar} {σ₀ : qbar →+* ℂ}
    {t : (spread).T →+* ℂ} (ht : (σ₀.comp u₀).comp (spread).φ = t)
    (v : Σ i, J i) :
    (σ₀.comp u₀).comp (a.roomMap F levels e₀ he₀ v) =
      t.comp ((spread).frame v) := by
  rw [← (spread).frame_joint v, ← RingHom.comp_assoc, ht]

end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
