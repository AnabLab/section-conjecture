import SectionConjecture.LogBound.TraceCharts.SeedRoute
import SectionConjecture.LogBound.TraceCharts.RebaseJoint

/-!
# Transporting the joint fibre of all seed lines

Trmark 189–209. The scalar change fixes the coordinates of each
zero section. Use the subring of fixed functions on the common cover
to transport the graph once, leaving every room restriction unchanged.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}


open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport


namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

local notation "xb" => AtOrder.base a F levels e₀ he₀
local notation "rAt" v => AtOrder.room a F levels e₀ he₀ v

/-- Functions from a single room inside the full tensor product. -/
def roomToJoint (v : Σ t, J t) : (rAt v).E →+* Towers :=
  (PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) v).toRingHom.comp
    (SheetAlgebras.res (rAt v) (a.clear F levels v))

local notation "inc" => a.roomToJoint F levels e₀ he₀
variable {Ω : Type} [CommRing Ω]

private def overRooms (x : N₁ →+* Ω) :
    Sol x Towers ≃ ∀ v, Sol (x.comp (SheetAlgebras.central (rAt v) (a.clear F levels v))) (rAt v).E :=
  (AtOrder.fibre a F levels e₀ he₀ x).trans (Equiv.piCongrRight fun v =>
    SheetAlgebras.solEquiv (rAt v) (a.clear F levels v) x)

local notation "rooms" => a.overRooms F levels e₀ he₀

section
variable {x y : C.P.Cover B.ring →+* Ω} (g : Ω ≃+* Ω)
  (hxy : ∀ i, g.toRingHom.comp (x.comp (a.coverBase i)) = y.comp (a.coverBase i))

/-- Transport all markings over the same two points of the translated cover. -/
def changeRooms : Sol x Towers ≃ Sol y Towers :=
  (rooms x).trans ((Equiv.piCongrRight fun v => RebasePoints.mapEquiv g
    (SheetAlgebras.central_comp (rAt v) (a.clear F levels v) g (hxy v.1))).trans (rooms y).symm)

/-- Every named function is evaluated with the same scalar change. -/
theorem changeRooms_apply (δ : Sol x Towers) (v : Σ t, J t) (z : (rAt v).E) :
    a.changeRooms F levels e₀ he₀ g hxy δ (inc v z) = g (δ (inc v z)) := by
  let f := Equiv.piCongrRight fun v => RebasePoints.mapEquiv (E := (rAt v).E) g
    (SheetAlgebras.central_comp (rAt v) (a.clear F levels v) g (hxy v.1))
  exact DFunLike.congr_fun (congrFun ((rooms y).apply_symm_apply (f (rooms x δ))) v) z
end

private theorem joint_lift {x y : N₁ →+* Ω}
    (h : ∀ i, x.comp (a.coverBase i) = y.comp (a.coverBase i))
    (u : Sol x Towers) : ∃ v : Sol y Towers, ∀ i c, v (inc i c) = u (inc i c) := by
  let g := RingEquiv.refl Ω
  have hxy (i : S) : g.toRingHom.comp (x.comp (a.coverBase i)) = y.comp (a.coverBase i) := h i
  exact ⟨a.changeRooms F levels e₀ he₀ g hxy u,
    fun i c => (a.changeRooms_apply F levels e₀ he₀ g hxy u i c).trans rfl⟩

private theorem joint_ext {x : N₁ →+* Ω} (u v : Sol x Towers)
    (h : ∀ i c, u (inc i c) = v (inc i c)) : u = v :=
  (rooms x).injective (funext fun i => Sol.ext (h i))

/-- One graph equivalence and its readings on every sheet of both lists.
No compatibility between the ranks or the levels of different seeds is needed. -/
theorem transport_levels (j : N₁ ≃+* N₁)
    (hb : ∀ i, j.toRingHom.comp (a.coverBase i) = a.coverBase i) :
    ∃ e : Towers ≃+* Towers,
      (∀ b, e (algebraMap N₁ Towers b) = algebraMap N₁ Towers (j b)) ∧
      ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
        a.SameReadings F levels e₀ he₀ u (u.comp e.toRingHom) := by
  let fixed := j.toRingHom.eqLocus (RingHom.id N₁)
  have hj : j.toRingHom.comp fixed.subtype = fixed.subtype := RingHom.ext fun c => c.property
  have factor {x y : N₁ →+* Towers} (h : x.comp fixed.subtype = y.comp fixed.subtype)
      (i : S) : x.comp (a.coverBase i) = y.comp (a.coverBase i) :=
    RingHom.ext fun c => RingHom.congr_fun h ⟨a.coverBase i c, RingHom.congr_fun (hb i) c⟩
  obtain ⟨e, he, hr⟩ := joint_change (I := Σ t, J t) (E := Towers) (D := fun i => (rAt i).E)
    (fun i => (inc i)) fixed.subtype
    (fun h => a.joint_lift F levels e₀ he₀ (factor h)) (a.joint_ext F levels e₀ he₀) j hj
  refine ⟨e, he, fun u => ?_⟩
  have h : (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) :=
    RingHom.ext fun z => congrArg u (he z).symm
  refine ⟨h, fun i => ?_, fun i v => ?_⟩
  · rw [← h]
    exact (congrArg (fun f => (xb u).comp f) (hb i)).symm
  · exact RingHom.ext fun c => congrArg u (hr ⟨i, v⟩ c).symm

end SeedLines
end SectionConjecture.LogBound.TraceCharts
