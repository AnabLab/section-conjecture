import SectionConjecture.LogBound.TraceCharts.RebaseRooms
import SectionConjecture.LogBound.TraceCharts.SampledGate
import SectionConjecture.LogBound.TraceCharts.OrderedSheets

/-!
# Retaining a restricted path on the changed fibre

Use the same central room points in the rational chart. This keeps
the formal markings, with the original sequence of vertices and
frame elements, before applying any complex embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

/-- Descend a comparison of the full fibre to the chosen order,
remembering the permutation of the underlying lifts. -/
theorem ordered_comparison {A N D k Γ : Type} [CommRing A] [CommRing N] [CommRing D]
    [Algebra A N] [Algebra N D] [Field k] [Fintype Γ] [Nonempty Γ]
    {b : A →+* k} (r : MarkingOrder Γ (fun x : Sol b N => Sol x.toRingHom D))
    (rel : (D →+* qbar) → (D →+* qbar) → Prop)
    (g : k ≃+* k) (e : Equiv.Perm (Sol b N))
    (h : ∃ f : Equiv.Perm (Σ u : Sol b N, Sol u.toRingHom D), (∀ u, (f u).1 = e u.1) ∧
      ∀ u (χ ψ : k →+* qbar), ψ.comp g.toRingHom = χ →
        rel (χ.comp u.2.toRingHom) (ψ.comp (f u).2.toRingHom)) :
    ∃ d : Equiv.Perm (Fin r.marks), (∀ w, r.base (r.lift (d w)) = e (r.base (r.lift w))) ∧
      ∀ (χ ψ : k →+* qbar), ψ.comp g.toRingHom = χ → ∀ w,
        rel (orderedSheet b χ r w) (orderedSheet b ψ r (d w)) := by
  obtain ⟨f, hf₀, hf⟩ := h
  refine ⟨r.marked.trans (f.trans r.marked.symm), ?_, ?_⟩
  · intro w
    change (r.marked (r.marked.symm (f (r.marked w)))).1 = e (r.marked w).1
    rw [r.marked.apply_symm_apply, hf₀]
  intro χ ψ h w
  change rel _ (ψ.comp (r.marked (r.marked.symm (f (r.marked w)))).2.toRingHom)
  rw [r.marked.apply_symm_apply]
  exact hf _ χ ψ h

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

section Vertex

variable {f : Pass R.cage.W (chart c).U} (F : BlockFrames R.cage a f)
  (b : ℕ) (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b)

local notation "r" => R.room F b j
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)

include h₀ hb in
private theorem vertex_eq {x y : C.P.Cover B.ring →+* qbar}
    (δ : Sol x (R.sheet F b j)) (δ' : Sol y (R.sheet F b j))
    (hx : x.comp R.coverBase = y.comp R.coverBase)
    (hδ : δ.toRingHom.comp (R.res F b j) = δ'.toRingHom.comp (R.res F b j)) :
    (R.sampledVertex F b j h₀ hb x δ).1 = (R.sampledVertex F b j h₀ hb y δ').1 := by
  let v (p : R.M.D.R →+* qbar) (q : (r).E →+* qbar)
      (h : Clear R.M.line (R.M.centre j) p) (h' : (r).Over p q) :
      (R.lineLevel F b).A →+* Puiseux (U₀).Var qbar :=
    let M := (R.marked F h₀ hb p).atVertex (R.M.centre j) h (R.order b j) (R.pitch F b j)
    let U := (U₀).withVertex (R.M.centre j)
    EndpointBase.vertexMarking (M := M) (U := U) (RoomEndpoint.liftThrough M U r q h')
  change v (x.comp R.coverBase) (δ.toRingHom.comp (R.res F b j))
    (SheetAlgebras.clear_comp (R.clear_vertex F b j) x) (R.sheet_over F b j h₀ hb x δ) =
    v (y.comp R.coverBase) (δ'.toRingHom.comp (R.res F b j))
    (SheetAlgebras.clear_comp (R.clear_vertex F b j) y) (R.sheet_over F b j h₀ hb y δ')
  congr 1

end Vertex

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))
local notation "levelAt" i => R.lineLevel (frames i) (levels i)
variable [DecidableEq J] {Y₀ : Type}
  {l b₀ : ℕ}

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd
local notation "rr" => R.roomReading allPaths allFrames allLevels Prod.snd

/-- Two joint points give the same restricted base and every
one of the named rooms. -/
def SameReadings (x y : Towers →+* qbar) : Prop :=
  (xb x).comp R.coverBase = (xb y).comp R.coverBase ∧ ∀ i, rr i x = rr i y

/-- Every visit in a prescribed walk, with its own frame translation,
has exactly the same marking after restriction to the new fibre. -/
theorem sampledRoute_eq {x y : Towers →+* qbar}
    (h : R.SameReadings paths frames levels x y)
    (i : Λ₀) (h₀ : 1 ≤ b₀) (hi : b₀ ≤ levels i)
    (pr : Fin (l + 1) → J) (g : J → Γ (levels i))
    (shear : Fin (l + 1) → Equiv.Perm Y₀) (a₀ : Fin (l + 1)) :
    (R.sampledRoute paths frames levels x i h₀ hi pr g shear a₀).1 =
      (R.sampledRoute paths frames levels y i h₀ hi pr g shear a₀).1 := by
  exact congrArg ((levelAt i).push (g (pr a₀)))
    (R.vertex_eq (frames i) (levels i) (pr a₀) h₀ hi
      (R.sampledSheet paths frames levels x i (pr a₀))
      (R.sampledSheet paths frames levels y i (pr a₀)) h.1 (h.2 (i, pr a₀)))

variable [Fintype Λ₀] [Fintype J]

local notation "R₁" => Localization.Away C.P.d
local notation "fibre" x => Σ u : Sol x N₁, Sol (Sol.toRingHom u) Towers

/-- First change the point of the translated cover and then change
all the rooms over it. This bijection also keeps the formal functions
on the entire walk after the scalar embeddings have been applied. -/
theorem reindex {x y : R₁ →+* k}
    (g : k ≃+* k) (e : Sol x N₁ ≃ Sol y N₁)
    (he : ∀ u, g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
      (e u).toRingHom.comp R.coverBase) :
    ∃ d : (fibre x) ≃ (fibre y), (∀ u, (d u).1 = e u.1) ∧
      ∀ (u : fibre x) (χ ψ : k →+* qbar),
      ψ.comp g.toRingHom = χ →
      R.SameReadings paths frames levels (χ.comp u.2.toRingHom)
        (ψ.comp (d u).2.toRingHom) := by
  let f (u : Sol x N₁) : Sol u.toRingHom Towers ≃ Sol (e u).toRingHom Towers :=
    R.changeRooms allPaths allFrames allLevels Prod.snd g (he u)
  refine ⟨Equiv.sigmaCongr e f, fun _ => rfl, fun u χ ψ h => ⟨?_, fun i => ?_⟩⟩
  · refine RingHom.ext fun a => ?_
    change χ (u.2 (algebraMap N₁ Towers (R.coverBase a))) =
      ψ (f u.1 u.2 (algebraMap N₁ Towers (R.coverBase a)))
    rw [u.2.commutes, (f u.1 u.2).commutes, ← h]
    exact congrArg ψ (RingHom.congr_fun (he u.1) a)
  · refine RingHom.ext fun a => ?_
    let b := R.roomToJoint allPaths allFrames allLevels Prod.snd i a
    change χ (u.2 b) = ψ (f u.1 u.2 b)
    rw [← h]
    exact congrArg ψ (R.changeRooms_apply allPaths allFrames allLevels Prod.snd
      g (he u.1) u.2 i a).symm

variable {Z : Type} [Fintype Z] [Nonempty Z]

local notation "fibre₀" => (fun u : Sol C.P.zeroPoint N₁ => Sol (Sol.toRingHom u) Towers)

/-- A single permutation works for every walk and every window.
Use `sampledRoute_eq` at the compared positions. -/
theorem ordered_walk (r : MarkingOrder Z fibre₀)
    (g : k ≃+* k) (e : Equiv.Perm (Sol C.P.zeroPoint N₁))
    (he : ∀ u, g.toRingHom.comp (u.toRingHom.comp R.coverBase) =
      (e u).toRingHom.comp R.coverBase) :
    ∃ d : Equiv.Perm (Fin r.marks),
      (∀ w, r.base (r.lift (d w)) = e (r.base (r.lift w))) ∧
      ∀ (χ ψ : k →+* qbar), ψ.comp g.toRingHom = χ → ∀ w,
        R.SameReadings paths frames levels (orderedSheet C.P.zeroPoint χ r w)
          (orderedSheet C.P.zeroPoint ψ r (d w)) :=
  ordered_comparison r (R.SameReadings paths frames levels) g e
    (R.reindex paths frames levels g e he)

end BlockModel
end SectionConjecture.LogBound.TraceCharts
