import SectionConjecture.LogBound.TraceCharts.GraphCover
import SectionConjecture.LogBound.TraceCharts.MarkingAlgebra
import SectionConjecture.LogBound.TorusCharts.LevelMarkings

/-!
# The graph data of the joint markings over one translated open

Part of the étale cover of the window index (#2120). Over one
translated principal open `C : D.OnCover s z σ` (#2806) the base ring
is `R = Localization.Away C.P.d` and the cover ring is
`E = C.P.Cover B.ring`. For frame covers `A j` over `E`, one per named
vertex or system, the joint markings are the solutions of
`⨂[E] j, A j` (`MarkingAlgebra`).

* `Evaluation`: the evaluation of the origin chart in period
  coordinates. It is periodic, holomorphic on the open `S`, and
  `C.P.d` does not vanish on `S`. This is the input (I2) of #2120.
* `Evaluation.ρ`: the evaluation of `R` obtained from it, periodic and
  holomorphic on `S` (`ρ_periodic`, `ρ_holo`).
* `graphData`: the `GraphData` of #2835 for `D = ⨂[E] j, A j` with `P`
  windows over each joint marking. Its count is
  `finrank K L * (∏ j, finrank E (A j)) * P`, that of
  `Centre.Paths.OnCover.marks_eq` times `P`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section
open OAI.NumberTheory.Transcendence Module Trace TraceRows SAV
open TorusCharts Vertical AV
open scoped TensorProduct

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} (C : D.OnCover s z σ)
  {g : ℕ} (Λ : Trace.Basis g) (S : Set (Space g))

/-- **(I2) of #2120.** The evaluation of the origin chart in period
coordinates: periodic, over the complex embedding, holomorphic on `S`,
and with `C.P.d` nonzero on `S`. -/
structure Evaluation where
  u : Space g → (O.R →+* ℂ)
  scalars : ∀ x, (u x).comp (algebraMap k O.R) = σ
  periodic : ∀ m x, u (x + period Λ m) = u x
  unit : ∀ x ∈ S, u x C.P.d ≠ 0
  holo : ∀ r, ∀ x ∈ S, AnalyticAt ℂ (fun y => u y r) x

namespace Evaluation

variable {C Λ S} (ev : Evaluation C Λ S) {x₀ : Space g} (h₀ : x₀ ∈ S)

/-- Where `C.P.d` vanishes, evaluate at the fixed point `x₀` instead. -/
def site (x : Space g) : Space g := if ev.u x C.P.d ≠ 0 then x else x₀

include h₀ in
theorem site_unit (x : Space g) : IsUnit (ev.u (ev.site (x₀ := x₀) x) C.P.d) := by
  unfold site
  split_ifs with h
  · exact isUnit_iff_ne_zero.mpr h
  · exact isUnit_iff_ne_zero.mpr (ev.unit x₀ h₀)

theorem site_of_mem {x : Space g} (hx : x ∈ S) : ev.site (x₀ := x₀) x = x :=
  by simp [site, ev.unit x hx]

theorem u_site_periodic (m : Fin (2 * g) → ℤ) (x : Space g) :
    ev.u (ev.site (x₀ := x₀) (x + period Λ m)) = ev.u (ev.site (x₀ := x₀) x) := by
  unfold site
  rw [ev.periodic]
  split_ifs <;> simp [ev.periodic]

/-- The evaluation of the localized ring of the translated open. -/
def ρ (x : Space g) : Localization.Away C.P.d →+* ℂ :=
  IsLocalization.Away.lift C.P.d (ev.site_unit h₀ x)

private theorem lift_congr {f f' : O.R →+* ℂ} (e : f = f') (hf : IsUnit (f C.P.d))
    (hf' : IsUnit (f' C.P.d)) :
    IsLocalization.Away.lift (S := Localization.Away C.P.d) C.P.d hf =
      IsLocalization.Away.lift C.P.d hf' := by
  subst e
  rfl

theorem ρ_algebraMap (x : Space g) (a : O.R) :
    ev.ρ h₀ x (algebraMap O.R _ a) = ev.u (ev.site (x₀ := x₀) x) a :=
  IsLocalization.Away.lift_eq C.P.d (ev.site_unit h₀ x) a

theorem ρ_periodic (m : Fin (2 * g) → ℤ) (x : Space g) :
    ev.ρ h₀ (x + period Λ m) = ev.ρ h₀ x :=
  lift_congr (ev.u_site_periodic m x) _ _

/-- The evaluation of every element of the localized ring is
holomorphic on `S`. -/
theorem ρ_analyticAt (r : Localization.Away C.P.d) {x : Space g} (hx : x ∈ S) :
    AnalyticAt ℂ (fun y => ev.ρ h₀ y r) x := by
  obtain ⟨⟨a, ⟨_, ⟨j, rfl⟩⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers C.P.d) r
  simp only [map_pow] at hr
  have hd : AnalyticAt ℂ (fun y => ev.u y C.P.d) x := ev.holo C.P.d x hx
  have hne : ∀ᶠ y in nhds x, ev.u y C.P.d ≠ 0 :=
    hd.continuousAt.eventually_ne (ev.unit x hx)
  have hq : AnalyticAt ℂ (fun y => ev.u y a / ev.u y C.P.d ^ j) x :=
    (ev.holo a x hx).div (hd.pow j) (pow_ne_zero _ (ev.unit x hx))
  refine hq.congr ?_
  filter_upwards [hne] with y hy
  have hs : ev.site (x₀ := x₀) y = y := by simp [site, hy]
  have h := congrArg (ev.ρ h₀ y) hr
  rw [map_mul, map_pow, ρ_algebraMap, ρ_algebraMap, hs] at h
  rw [← h, mul_div_assoc, div_self (pow_ne_zero _ hy), mul_one]

theorem ρ_holo (r : Localization.Away C.P.d) :
    ContDiffOn ℂ 1 (fun y => ev.ρ h₀ y r) S :=
  fun _ hx => (ev.ρ_analyticAt h₀ r hx).contDiffAt.contDiffWithinAt

end Evaluation

section Graph

variable {T : Type} [Fintype T] [DecidableEq T] (A : T → Type) [∀ j, CommRing (A j)]
  [∀ j, Algebra (C.P.Cover B.ring) (A j)]
  [∀ j, Module.Finite (C.P.Cover B.ring) (A j)] [∀ j, Module.Free (C.P.Cover B.ring) (A j)]
  [∀ j, Algebra.Etale (C.P.Cover B.ring) (A j)]

/-- The cover ring is free over the translated open. -/
theorem free_cover : Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring) := by
  let := C.P.ψ.toRingHom.toAlgebra
  have : Module.Free (Localization.Away B.chart.h) B.ring := B.M.free
  infer_instance

/-- The rank of the cover ring is the degree of the spread. -/
theorem finrank_cover (χ : Localization.Away C.P.d →+* ℂ) :
    finrank (Localization.Away C.P.d) (C.P.Cover B.ring) = finrank K L := by
  have := free_cover C
  have := C.P.finite B.ring
  have := C.P.etale B.ring
  have := Sol.finite (A := C.P.Cover B.ring) χ
  have := Fintype.ofFinite (Sol χ (C.P.Cover B.ring))
  rw [← Sol.card χ, ← Nat.card_eq_fintype_card, C.card_at χ]

variable {C Λ S} [FiniteDimensional K L]

/-- **The graph data of the joint markings** over the translated open,
with `P` windows over each joint marking. -/
def graphData (ev : Evaluation C Λ S) {x₀ : Space g} (h₀ : x₀ ∈ S) (P : ℕ) :
    GraphData g Λ S (finrank K L * (∏ j, finrank (C.P.Cover B.ring) (A j)) * P) :=
  have := free_cover C
  have := C.P.finite B.ring
  have := C.P.etale B.ring
  have : Nontrivial (Localization.Away C.P.d) := (ev.ρ h₀ x₀).domain_nontrivial
  have : Nontrivial (C.P.Cover B.ring) :=
    Module.nontrivial_of_finrank_pos (R := Localization.Away C.P.d)
      (by rw [finrank_cover C (ev.ρ h₀ x₀)]; exact Module.finrank_pos)
  have := MarkingAlgebra.free_joint (R := Localization.Away C.P.d)
    (F := C.P.Cover B.ring) (A := A)
  have := MarkingAlgebra.finite_joint (R := Localization.Away C.P.d)
    (F := C.P.Cover B.ring) (A := A)
  have := MarkingAlgebra.etale_joint (R := Localization.Away C.P.d)
    (F := C.P.Cover B.ring) (A := A)
  { R := Localization.Away C.P.d
    D := ⨂[C.P.Cover B.ring] j, A j
    etale := MarkingAlgebra.etale_joint
    finite := MarkingAlgebra.finite_joint
    free := MarkingAlgebra.free_joint
    w := P
    count := by
      rw [MarkingAlgebra.finrank_joint, finrank_cover C (ev.ρ h₀ x₀)]
    ρ := ev.ρ h₀
    periodic := fun m x => ev.ρ_periodic h₀ m x
    holo := ev.ρ_holo h₀
    m := finrank (Localization.Away C.P.d) (⨂[C.P.Cover B.ring] j, A j)
    coord := Module.finBasis _ _
    separates := fun _ =>
      MarkingAlgebra.sol_injective _ (MarkingAlgebra.adjoin_basis (Module.finBasis _ _)) _ }

theorem graphData_ρ (ev : Evaluation C Λ S) {x₀ : Space g} (h₀ : x₀ ∈ S) (P : ℕ) :
    (graphData A ev h₀ P).ρ = ev.ρ h₀ := rfl

theorem graphData_w (ev : Evaluation C Λ S) {x₀ : Space g} (h₀ : x₀ ∈ S) (P : ℕ) :
    (graphData A ev h₀ P).w = P := rfl

/-- The coordinates generate the joint marking algebra, as
`GraphData.differentiableOn_value` asks. -/
theorem graphData_adjoin (ev : Evaluation C Λ S) {x₀ : Space g} (h₀ : x₀ ∈ S) (P : ℕ) :
    Algebra.adjoin (graphData A ev h₀ P).R (Set.range (graphData A ev h₀ P).coord) = ⊤ :=
  MarkingAlgebra.adjoin_basis _

end Graph

end

end SectionConjecture.LogBound.TraceCharts
