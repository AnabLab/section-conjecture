import SectionConjecture.LogBound.TraceCharts.SeedGraph
import SectionConjecture.LogBound.TraceCharts.SeedLists
import SectionConjecture.LogBound.TraceCharts.IssuedList
import SectionConjecture.LogBound.MovingGates.Substituted

/-!
# The issued vertex lists of one seed

Trlist 46–63, trmark 189–219 and Proof-InternalSpecialization §1.
This is the per-seed form of `IssuedList`. Every seed keeps its own
punctured line and its own frames. Its sheets all lie over the
common translated cover. The sheets are read through an
algebraically closed lift followed by a scalar embedding, and the
index of every named vertex is kept, including vertices that a
particular walk does not use.

The per-seed facts proved here are the finiteness and nonemptiness
of an issued fibre and the rootedness of the issued markings.
`SeedLines.issuedList` states the list on the factor
`SeedLines.sheet` of the joint marking algebra, at the joint root
order of all seeds.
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
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R}

section Line

variable {J I H : Type} {D : B.Paths J I H} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

namespace SeedLine

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e : ℕ+} (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e.val)
  (j : J) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (x : C.P.Cover B.ring →+* k)
  (χ : k →+* qbar) (q₀ : R.M.D.R →+* qbar)

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "seed₀" => R.seedMarked he h₀ hb q₀
local notation "M₀" => R.seedMarked he h₀ hb (RingHom.comp (RingHom.comp χ x) R.coverBase)
local notation "X₀" => R.spread (F.level b₀)

/-- The vertex list of one seed for `LevelsAt.witness`. Its index type
is the type of solutions of the corresponding factor of the issued
frame, over the lift `x` itself. -/
def seedIssuedList :
    FullList seed₀ U₀ ((χ.comp x).comp R.coverBase) (fun _ : Fin 1 => R.M.centre j)
      (fun _ => if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0)
      (seed₀).e (Sol x (R.seedSheet he j)) :=
  (R.seedSampledList he j h₀ hb (χ.comp x) q₀).reindex (scalarSheets x χ)

theorem seedIssuedList_γ (δ : Sol x (R.seedSheet he j)) (i : Fin 1) :
    (R.seedIssuedList he j h₀ hb x χ q₀).γ δ i =
      (R.seedSampledVertex he j h₀ hb (χ.comp x) (δ.map χ)).1 := rfl

/-- An issued fibre of one seed is finite, by embedding it in the complex
fibre. This needs no freeness of the single factor. -/
theorem seedIssued_finite : Finite (Sol x (R.seedSheet he j)) := by
  have := LocalFree.finite_sol (D := R.seedSheet he j) (σ.comp x)
  refine Finite.of_injective (fun δ : Sol x (R.seedSheet he j) => δ.map σ) ?_
  exact fun _ _ h => Sol.ext fun a => σ.injective (DFunLike.congr_fun h a)

include χ in
/-- Every sheet of the scalar extension descends to the lift. -/
theorem seedIssued_nonempty : Nonempty (Sol x (R.seedSheet he j)) :=
  (SheetAlgebras.sheet_nonempty (R.seedRoom he j) (R.seedClear F b j) (χ.comp x)).map
    (scalarSheets x χ).symm

/-- At the common point the one-vertex estimate is used only for
rootedness. The ink of this proof need not be the receiver ink. -/
theorem seedIssuedList_rooted {Z : Type} (s' : Subst (U₀).Var Z qbar)
    (hkeep : none ∉ s'.moved) (δ : Sol x (R.seedSheet he j)) (i : Fin 1) (g : (seed₀).F.A) :
    (R.seedIssuedList he j h₀ hb x χ q₀).γ δ i g ∈ s'.Rooted := by
  let τ := algebraMap qbar ℂ
  let r := (X₀).route (l := 0) (fun _ => j) (fun _ => Equiv.refl Unit)
  have hr : r.Fit M₀ :=
    (X₀).route_fit (M := M₀) (τ.comp (χ.comp x)) τ rfl _ _
  let γ : r.Markings M₀ U₀ := fun _ =>
    R.seedSampledVertex he j h₀ hb (χ.comp x) (δ.map χ)
  obtain ⟨_, _, _, h⟩ := lit_route U₀ r
  obtain ⟨_, _, _, hl⟩ := h M₀ hr
  exact (hl γ 0).2.rooted s' hkeep g

end SeedLine

end Line

namespace SeedLines

variable [IsAlgClosed k] {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) [Fintype S] (levels : S → ℕ)
  (v : Σ t, J t) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels v.1)
  (x : C.P.Cover B.ring →+* k) (χ : k →+* qbar) (q₀ : (a.line v.1).M.D.R →+* qbar)

/-- The issued list at a named vertex of a seed, indexed by the solutions
of the factor of the joint marking algebra at that vertex. All seeds use
the joint root order. -/
def issuedList :
    FullList ((a.line v.1).seedMarked ((a.family F).dvd_order levels v.1) h₀ hb q₀)
      ((a.line v.1).M.D.coords (a.line v.1).M.line (a.line v.1).M.cusp
        ((F v.1).level b₀))
      ((χ.comp x).comp (a.coverBase v.1)) (fun _ : Fin 1 => (a.line v.1).M.centre v.2)
      (fun _ => if (a.line v.1).M.centre v.2 ∈ (a.line v.1).M.line.holes then
        Polynomial.X else 0)
      ((a.line v.1).seedMarked ((a.family F).dvd_order levels v.1) h₀ hb q₀).e
      (Sol x (a.sheet F levels v)) :=
  (a.line v.1).seedIssuedList ((a.family F).dvd_order levels v.1) v.2 h₀ hb x χ q₀

theorem issuedList_eq :
    issuedList a F levels v h₀ hb x χ q₀ =
      (a.line v.1).seedIssuedList ((a.family F).dvd_order levels v.1) v.2 h₀ hb x χ q₀ :=
  rfl

end SeedLines
end SectionConjecture.LogBound.TraceCharts
