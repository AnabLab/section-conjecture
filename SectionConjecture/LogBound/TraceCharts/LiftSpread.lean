import SectionConjecture.LogBound.TraceCharts.FibreDecks

/-!
# Points of the spread over the translated base

A solution on the spread over the restriction of a given base point
lifts to the joint algebra. Restrict on each room, use the sheet
equivalence, and combine the solutions before comparing any readings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open scoped TensorProduct

namespace SheetAlgebras

variable {A G E E' : Type} [CommRing A] [Group G] [CommRing E] [CommRing E']
  {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
  {base : A →+* E} {base' : A →+* E'} (h : ClearOver C c base) (h' : ClearOver C c base')
  (ω : E →+* E') (hω : ω.comp base = base')

/-- Base change of a sheet leaves the chosen room point unchanged. -/
theorem lift_sheetMap {Ω : Type} [CommRing Ω] (x : E' →+* Ω)
    (t : Sol (x.comp ω) (Sheet r h)) :
    ∃ u : Sol x (Sheet r h'), u.toRingHom.comp (sheetMap r h h' ω hω) = t.toRingHom := by
  let p : Sol (x.comp (central r h')) r.E :=
    ⟨t.toRingHom.comp (res r h), fun d => by
      rw [RingHom.comp_apply, res_algebraMap, ← comp_central r h h' ω hω]
      exact t.commutes _⟩
  let u := (solEquiv r h' x).symm p
  refine ⟨u, sheet_ext r h (RingHom.ext fun z => ?_) (RingHom.ext fun z => ?_)⟩
  · simp only [RingHom.comp_apply, sheetMap_algebraMap]
    exact (u.commutes (ω z)).trans (t.commutes z).symm
  · simp only [RingHom.comp_apply, sheetMap_res]
    exact congrArg (fun s : Sol (x.comp (central r h')) r.E => s z)
      ((solEquiv r h' x).apply_symm_apply p)

end SheetAlgebras

namespace PiBase

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W N : Type} [CommRing W] [CommRing N]
  (ω : W →+* N) {X Y : ι → Type} [∀ i, CommRing (X i)] [∀ i, CommRing (Y i)]
  [∀ i, Algebra W (X i)] [∀ i, Algebra N (Y i)]
  (g : ∀ i, X i →+* Y i) (hg : ∀ i w, g i (algebraMap W (X i) w) = algebraMap N (Y i) (ω w))


/-- Lift a point of the whole product once the lifts on the individual
factors have been specified over one common point of the new base. -/
theorem lift_map {Ω : Type} [CommRing Ω] (x : N →+* Ω)
    (lift : ∀ i (s : Sol (x.comp ω) (X i)), ∃ u : Sol x (Y i),
      u.toRingHom.comp (g i) = s.toRingHom)
    (t : Sol (x.comp ω) (⨂[W] i, X i)) :
    ∃ u : Sol x (⨂[N] i, Y i), u.toRingHom.comp (map ω g hg) = t.toRingHom := by
  choose s hs using fun i => lift i (MarkingAlgebra.solEquiv (x.comp ω) t i)
  let u := (MarkingAlgebra.solEquiv x).symm s
  let t' : Sol (x.comp ω) (⨂[W] i, X i) :=
    ⟨u.toRingHom.comp (map ω g hg), fun w => by
      rw [RingHom.comp_apply, map_algebraMap]
      exact u.commutes _⟩
  have he : t' = t := by
    apply (MarkingAlgebra.solEquiv (x.comp ω)).injective
    refine funext fun i => Sol.ext fun y => ?_
    change u (map ω g hg (PiTensorProduct.singleAlgHom (R := W) (A := X) i y)) = _
    rw [map_single, ← MarkingAlgebra.solEquiv_apply]
    rw [show MarkingAlgebra.solEquiv x u = s from (MarkingAlgebra.solEquiv x).apply_symm_apply s]
    exact RingHom.congr_fun (hs i) y
  exact ⟨u, congrArg (fun r : Sol (x.comp ω) (⨂[W] i, X i) => r.toRingHom) he⟩

end PiBase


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
/-- Transport one tuple of frames, then lift over the prescribed point.
The same ticket works even for incidences chosen after the transport. -/
theorem lift_reference (x : C.P.Cover B.ring →+* qbar) (t : (spread).T →+* ℂ) :
    ∃ u₀ : Sol x (tower), ∀ α : SpreadIncidence (spread),
      α.inc.read u₀.toRingHom = RoomPoints.coordAt α.inc.base α.inc.coord (t.comp α.θ) := by
  let Js := AtSpread.jointSpread a F levels e₀ he₀
  let ω : Js.W →+* C.P.Cover B.ring := AtSpread.toCover a F levels
  obtain ⟨γ⟩ := EtSite.path_nonempty (ofRing (t.comp (algebraMap Js.W Js.T)))
    (ofRing (x.comp ω))
  let t₁ := γ.trSol (RoomPoints.point t)
  let p : Sol (x.comp ω) Js.T :=
    ⟨t₁.toRingHom, fun w =>
      (t₁.commutes w).trans (RingHom.congr_fun (rv_ofRing (x.comp ω)) w)⟩
  obtain ⟨u₀, hu⟩ := PiBase.lift_map (AtSpread.toCover a F levels)
    (AtSpread.sheetToCover a F levels e₀ he₀)
    (AtSpread.sheetToCover_algebraMap a F levels e₀ he₀) x
    (fun v => SheetAlgebras.lift_sheetMap _ (AtSpread.clearW a v) (a.clear F levels v)
      (AtSpread.toCover a F levels) (AtSpread.toCover_lineBase a F levels v.1) x) p
  have pull : u₀.toRingHom.comp Js.φ = t₁.toRingHom := hu
  refine ⟨u₀, fun α => ?_⟩
  rw [α.read_eq]
  change α.readT (u₀.toRingHom.comp Js.φ) = _
  rw [pull]
  exact RoomPoints.coordAt_trSol α.inc.invariant α.θ α.τ
    α.θ_base γ (RoomPoints.point t)
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end
