import SectionConjecture.LogBound.TraceCharts.BlockRooms
import SectionConjecture.LogBound.TraceCharts.GraphLift

/-!
# The joint graph supplies the central values for all the rooms

One local lift of the graph gives a holomorphic point of the translated
cover and a holomorphic central point of each room. These agree with
the graph marking throughout a neighbourhood on the graph.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct

namespace GraphData

variable {g n : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)} (G : GraphData g Λ S n)

/-- Local lift at an arbitrary graph point. On the graph the lift is
exactly the marking as a ring map, so all its restrictions agree at once. -/
theorem exists_marking_lift (hgen : Algebra.adjoin G.R (Set.range G.coord) = ⊤)
    (hS : IsOpen S) (hρ : ∀ r, ∀ z ∈ S, AnalyticAt ℂ (fun z => G.ρ z r) z)
    {p₀ : Space g × (Fin G.m → ℂ)} (hp₀ : p₀ ∈ G.graph ∩ S ×ˢ Set.univ) :
    ∃ Q : Space g → G.D →+* ℂ, Q p₀.1 = G.marking hp₀.1 ∧
      (∀ᶠ z in 𝓝 p₀.1, (∀ r, Q z (algebraMap G.R G.D r) = G.ρ z r) ∧
        ∀ d, AnalyticAt ℂ (fun w => Q w d) z) ∧
      ∀ᶠ p in 𝓝[G.graph ∩ S ×ˢ Set.univ] p₀, ∀ hp : p ∈ G.graph, G.marking hp = Q p.1 := by
  obtain ⟨Q, hQ, ha, he⟩ := G.exists_lift hgen hS hρ hp₀.2.1 hp₀.1.choose
  rw [hp₀.1.choose_spec, Prod.mk.eta] at he
  refine ⟨Q, hQ, ha, ?_⟩
  filter_upwards [he] with p he hp
  exact RingHom.ext fun d => (G.marking_apply hp d).trans (he d)

end GraphData

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)
local notation "cmAt" i => R.centreMap (frames i) (levels i) (vertices i)
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "resAt" i => R.res (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

/-- Map from one of the rooms to the joint graph algebra. -/
def roomToJoint (i : Λ₀) : (rAt i).E →+* Joint :=
  (PiTensorProduct.singleAlgHom i).toRingHom.comp (resAt i)

local notation "inclRoom" i => R.roomToJoint paths frames levels vertices i

theorem roomToJoint_algebraMap (i : Λ₀) (d : (rAt i).D) :
    (inclRoom i) (algebraMap (rAt i).D (rAt i).E d) =
      algebraMap N₁ Joint ((cmAt i) d) := by
  unfold roomToJoint
  rw [RingHom.comp_apply, res_algebraMap]
  exact (PiTensorProduct.singleAlgHom i).commutes _

theorem roomToJoint_rail (i : Λ₀) (P : R.M.D.R[X]) :
    (inclRoom i) ((rAt i).rail P) = algebraMap N₁ Joint (P.eval₂ R.coverBase 0) := by
  unfold roomToJoint
  rw [RingHom.comp_apply, res_rail]
  exact (PiTensorProduct.singleAlgHom i).commutes _

variable {Ω : Type} [CommRing Ω] (ψ : Localization.Away C.P.d →+* Ω)

section Points

variable [Fintype Λ₀]

/-- A graph marking is exactly one translated point together with one
central room point for each chosen coordinate, level and vertex. -/
def jointRooms :
    Sol ψ Joint ≃ Σ x : Sol ψ N₁, ∀ i, Sol (x.toRingHom.comp (cmAt i)) (rAt i).E :=
  (MarkingAlgebra.jointEquiv ψ).trans (Equiv.sigmaCongrRight fun x =>
    Equiv.piCongrRight fun i => SheetAlgebras.solEquiv (rAt i)
      (R.clear_vertex (frames i) (levels i) (vertices i)) x.toRingHom)

local notation "toRooms" => R.jointRooms paths frames levels vertices ψ

theorem jointRooms_fst (δ : Sol ψ Joint) (x : N₁) :
    ((toRooms) δ).1 x = δ (algebraMap N₁ Joint x) := rfl

theorem jointRooms_snd (δ : Sol ψ Joint) (i : Λ₀) (x : (rAt i).E) :
    ((toRooms) δ).2 i x = δ ((inclRoom i) x) := rfl

end Points

/-- A ring map out of the graph algebra gives a point of the translated cover. -/
def coverReading (u : Joint →+* Ω) : N₁ →+* Ω := u.comp (algebraMap N₁ Joint)

/-- The same map also gives the prescribed central point of each room. -/
def roomReading (i : Λ₀) (u : Joint →+* Ω) : (rAt i).E →+* Ω :=
  u.comp (inclRoom i)

local notation "xb" => R.coverReading paths frames levels vertices
local notation "δb" i => R.roomReading paths frames levels vertices i

/-- The descended chart point to which the moving chart's zero section
applies. Its coefficients are restrictions of the joint graph marking. -/
def chartReading (u : Joint →+* Ω) : R.M.A.R →+* Ω :=
  (xb u).comp ((C.P.fromSpread B.ring).comp R.M.A.incl)

local notation "cb" => R.chartReading paths frames levels vertices

omit [DecidableEq Λ₀] in
theorem chartReading_ev (u : Joint →+* Ω) :
    (cb u).comp R.M.D.ev = (xb u).comp R.coverBase := rfl

theorem roomReading_above (i : Λ₀) (u : Joint →+* Ω) (x : (rAt i).D) :
    (δb i) u (algebraMap (rAt i).D (rAt i).E x) = xb u ((cmAt i) x) := by
  change u ((inclRoom i) _) = _
  rw [roomToJoint_algebraMap]
  rfl

/-- In the notation of the analytic slice: as soon as the base family
is central, the chosen room point lies over its central value. -/
theorem roomReading_baseFamily {κ : Type} (i : Λ₀) (u : Joint →+* ℂ)
    (α : κ → R.M.D.R →+* ℂ) (t : κ → ℂ) (p₀ : (rAt i).D →+* ℂ) {w : κ}
    (ha : α w = (xb u).comp R.coverBase) (ht : t w = 0) (x : (rAt i).D) :
    (δb i) u (algebraMap (rAt i).D (rAt i).E x) =
      RoomMarks.baseFamily (rAt i) α t p₀ w x := by
  rw [roomReading_above, RoomSheets.baseFamily_central (rAt i)
    (R.clear_vertex (frames i) (levels i) (vertices i)) α t p₀ (xb u) ha ht]
  rfl

variable [Fintype Λ₀] [FiniteDimensional K L] {g : ℕ} {Λ : Trace.Basis g} {S : Set (Space g)}
  (ev : Evaluation C Λ S) {x₀ : Space g} (hx : x₀ ∈ S) (nWindows : ℕ)

local notation "Dg" => R.sheetGraph paths frames levels vertices ev hx nWindows

/-- One neighbourhood works for all the restrictions. The first
conclusion on the graph is the identity needed to descend local
windows. All the room readings are holomorphic on the base. -/
theorem exists_sheetLift (hS : IsOpen S) {p₀ : Space g × (Fin (Dg).m → ℂ)}
    (hp₀ : p₀ ∈ (Dg).graph ∩ S ×ˢ Set.univ) :
    ∃ q : Space g → Joint →+* ℂ, q p₀.1 = (Dg).marking hp₀.1 ∧
      (∀ᶠ p in 𝓝[(Dg).graph ∩ S ×ˢ Set.univ] p₀, ∀ hp : p ∈ (Dg).graph,
        (Dg).marking hp = q p.1) ∧
      ∀ᶠ z in 𝓝 p₀.1,
        (∀ d, xb (q z) (algebraMap (Localization.Away C.P.d) N₁ d) = ev.ρ hx z d) ∧
        (∀ d, AnalyticAt ℂ (fun w => xb (q w) d) z) ∧
        (∀ d, AnalyticAt ℂ (fun w => cb (q w) d) z) ∧
        ∀ i d, AnalyticAt ℂ (fun w => (δb i) (q w) d) z := by
  obtain ⟨q, hq, ha, he⟩ := (Dg).exists_marking_lift
    (R.sheetGraph_adjoin paths frames levels vertices ev hx nWindows)
    hS (fun r _ hz => ev.ρ_analyticAt hx r hz) hp₀
  refine ⟨q, hq, he, ?_⟩
  filter_upwards [ha] with z hz
  refine ⟨fun d => ?_, fun d => hz.2 (algebraMap N₁ Joint d),
    fun d => hz.2 (algebraMap N₁ Joint (C.P.fromSpread B.ring (R.M.A.incl d))),
    fun i d => hz.2 ((inclRoom i) d)⟩
  change q z (algebraMap N₁ Joint _) = _
  rw [← IsScalarTower.algebraMap_apply]
  exact hz.1 d

end BlockModel
end SectionConjecture.LogBound.TraceCharts
