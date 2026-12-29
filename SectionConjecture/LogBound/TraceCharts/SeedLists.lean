import SectionConjecture.LogBound.TraceCharts.SeedVertices
import SectionConjecture.LogBound.LocalSplitting.FixedConvention

/-!
# All markings at a vertex on the original seed line

Trmark 189–220. Restriction to the formal vertex preserves all central sheets
and their deck action. A change of centre leaves the torsor and the root order
fixed, so the receiver can read the list in the seed chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open VolumeComparison Puiseux MovingGates LocalSplitting
open scoped Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)

local notation "room₀" => R.seedRoom he j
local notation "S₀" => R.M.D.bottom R.M.line R.M.cusp (F.level b₀)
local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "V₀" => R.seedVertexChart he j h₀ hb χ
local notation "δ₀" => R.seedSampledVertex he j h₀ hb χ
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)

/-- The restricted formal marking still determines the central sheet. -/
theorem seedSampledVertex_injective : Function.Injective (fun δ => (δ₀ δ).1) := by
  intro δ δ' h
  apply (SheetAlgebras.solEquiv room₀ (R.seedClear F b j) χ).injective
  have eqs := EndpointBase.eq_of_vertexMarking_liftThrough
    (M := V₀) (U := (U₀).withVertex (R.M.centre j)) (r := room₀)
    (R.seedRoom_full he j) (R.seedSheet_over he j h₀ hb χ δ) (R.seedSheet_over he j h₀ hb χ δ') h
  exact Sol.ext (fun x => RingHom.congr_fun eqs x)

/-- Keep the restriction of the changed sheet on every function of
the original room, together with its action on the marking. -/
theorem seedSampledVertex_deck (δ : Sol χ (R.seedSheet he j)) (g : (M₀).G)
    (φ : (room₀).E →ₐ[(room₀).D] (room₀).E) (η : (room₀).M →+* (room₀).M)
    (hφ : ∀ x, η (algebraMap _ _ x) = algebraMap _ _ (φ x))
    (ht : ∀ y, η ((room₀).take y) = (room₀).take ((M₀).F.act g⁻¹ y)) :
    ∃ δ' : Sol χ (R.seedSheet he j),
      (∀ x, δ' (R.seedRes he j x) = δ (R.seedRes he j (φ x))) ∧
      (δ₀ δ').1 = (M₀).F.push g (δ₀ δ).1 := by
  let sol := SheetAlgebras.solEquiv room₀ (R.seedClear F b j) χ
  let δ' := sol.symm ((sol δ).comp φ)
  have read (x : (room₀).E) : δ' (R.seedRes he j x) = δ (R.seedRes he j (φ x)) :=
    DFunLike.congr_fun (sol.apply_symm_apply ((sol δ).comp φ)) x
  refine ⟨δ', read, ?_⟩
  let L := R.seedRoomLift he j h₀ hb χ δ
  let L' := R.seedRoomLift he j h₀ hb χ δ'
  exact EndpointBase.vertexMarking_push V₀ ((U₀).withVertex (R.M.centre j))
    room₀ L.δ L'.δ L.lift L'.lift g φ η hφ ht fun x =>
      (R.seedRoomLift_constant he j h₀ hb χ δ' x).trans
        ((read x).trans (R.seedRoomLift_constant he j h₀ hb χ δ (φ x)).symm)

set_option maxHeartbeats 400000 in
/-- A change of frame comes from a change of the central sheet in the same room. -/
theorem seedSampledVertex_closed (δ : Sol χ (R.seedSheet he j)) (g : (M₀).G) :
    ∃ δ', (δ₀ δ').1 = (M₀).F.push g (δ₀ δ).1 := by
  obtain ⟨φ, η, hφ, ht⟩ := (R.seedRoom_full he j).deck g
  exact (R.seedSampledVertex_deck he j h₀ hb χ δ g φ η hφ ht).imp fun _ h => h.2

variable (q₀ : R.M.D.R →+* qbar)

local notation "seed₀" => R.seedMarked he h₀ hb q₀

/-- Use the full sheet over the chosen lift in the chart frozen at the seed. -/
def seedSampledList :
    FullList seed₀ U₀ (χ.comp R.coverBase) (fun _ : Fin 1 => R.M.centre j)
      (fun _ => if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
      (seed₀).e (Sol χ (R.seedSheet he j)) :=
  fullList_at_vertex seed₀ (χ.comp R.coverBase) (M₀).clear U₀
    (R.M.centre j) (if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
    (fun δ => (δ₀ δ).1) (fun δ => (δ₀ δ).2)
    (R.seedSampledVertex_injective he j h₀ hb χ) (R.seedSampledVertex_closed he j h₀ hb χ)

theorem seedSampledList_γ (δ : Sol χ (R.seedSheet he j)) (i : Fin 1) :
    (R.seedSampledList he j h₀ hb χ q₀).γ δ i = (δ₀ δ).1 := rfl

/-- A price on every route applies to the one-vertex restriction of each sheet.
This supplies the lit-marking test for the level witness. -/
theorem seedSampledList_of_lit {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (u : Fin (l + 1) → J) (sh : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route u sh).Markings M₀ U₀), Lit ink ((X₀).route u sh) γ)
    (prop : Puiseux (U₀).Var qbar → Prop)
    (h : ∀ {Y' : Type} {M' : MarkedChart S₀} {ρ : Route S₀ Y'} {γ : ρ.Markings M' U₀},
      Lit ink ρ γ → ∀ i x, prop ((γ i).1 x)) (δ : Sol χ (R.seedSheet he j)) (i : Fin 1)
    (x : (seed₀).F.A) :
    prop ((R.seedSampledList he j h₀ hb χ q₀).γ δ i x) :=
  h (hlit (l := 0) (fun _ => j) (fun _ => Equiv.refl Unit) (fun _ => δ₀ δ)) 0 x

end SeedLine
end SectionConjecture.LogBound.TraceCharts
