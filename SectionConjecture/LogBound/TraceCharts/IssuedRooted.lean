import SectionConjecture.LogBound.TraceCharts.IssuedList
import SectionConjecture.LogBound.MovingGates.Substituted

/-!
# The domains of the issued sheets

Proof-InternalSpecialization §1. Restrict the marking at a common
lift to one named vertex. Its only possible pole is at the cusp,
so every substitution keeping that variable acts on it.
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

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)
  (b : ℕ) (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (x : C.P.Cover B.ring →+* k)
  (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "seed₀" => R.marked F h₀ hb q₀
local notation "M₀" => R.marked F h₀ hb (RingHom.comp (RingHom.comp χ x) R.coverBase)
local notation "X₀" => R.spread (F.level b₀)

/-- A finite étale fibre over the supplied lift is finite by embedding it in
the complex fibre. No freeness of a single factor is required. -/
theorem issued_finite : Finite (Sol x (R.sheet F b j)) := by
  have := LocalFree.finite_sol (D := R.sheet F b j) (σ.comp x)
  refine Finite.of_injective (fun δ : Sol x (R.sheet F b j) => δ.map σ) ?_
  exact fun _ _ h => Sol.ext fun a => σ.injective (DFunLike.congr_fun h a)

include χ in
/-- All sheets of the scalar extension descend to the lift. -/
theorem issued_nonempty : Nonempty (Sol x (R.sheet F b j)) :=
  (R.sheet_nonempty F b j (χ.comp x)).map (scalarSheets x χ).symm

/-- At the common point use the one-vertex estimate only for rootedness.
The ink in this proof need not be the receiver ink. -/
theorem issuedList_rooted {Z : Type} (s' : Subst (U₀).Var Z qbar) (hkeep : none ∉ s'.moved)
    (δ : Sol x (R.sheet F b j)) (i : Fin 1) (g : (seed₀).F.A) :
    (R.issuedList F b j h₀ hb x χ q₀).γ δ i g ∈ s'.Rooted := by
  let τ := algebraMap qbar ℂ
  let r := (X₀).route (l := 0) (fun _ => j) (fun _ => Equiv.refl Unit)
  have hr : r.Fit M₀ :=
    (X₀).route_fit (M := M₀) (τ.comp (χ.comp x)) τ rfl _ _
  let γ : r.Markings M₀ U₀ := fun _ =>
    R.sampledVertex F b j h₀ hb (χ.comp x) (δ.map χ)
  obtain ⟨_, _, _, h⟩ := lit_route U₀ r
  obtain ⟨_, _, _, hl⟩ := h M₀ hr
  exact (hl γ 0).2.rooted s' hkeep g

end BlockModel
end SectionConjecture.LogBound.TraceCharts
