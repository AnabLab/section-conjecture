import SectionConjecture.LogBound.TorusSelection.CodeReading
import SectionConjecture.LogBound.SeedEstimates.TowerStops

/-!
# Prepare the actual code frame and the tour in its rational chart

Trmark 155–220. Request the chart interpolation coefficients before
fixing the translated vertices. The hall of the system is based at the
same member of the finite fibre as `SeedLine.hall`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

open SeedEstimates.GeneratingLine
open scoped Polynomial

open SeedEstimates SeedEstimates.RootedSweep MarkedCharts.HallFrames
open Transport
open SectionConjecture.LogBound.LegendreBlock

variable [CharZero k] [IsAlgClosed k]

namespace CodeSeed

variable {I₀ : Type} [Fintype I₀] [DecidableEq I₀] {O₀ : VariationTuple}
    {V₀ : TensorPresentation O₀ I₀} (a : CodeSeed σ B.spreadChart V₀)

open Matrix Polynomial ArchSlice.Wire.ReferenceFeet
local instance instCodeTwo : Digit := ⟨2, Nat.prime_two⟩

/-- Chart of the composite with no vertex chosen yet. -/
abbrev EmptyModel :=
  LineModel B.spreadChart a.lift a.spec a.Q 0 (Empty.elim : Empty → B.ring)

variable (M : a.EmptyModel) (present : Nonempty B.Fibre)

abbrev hallAt :=
  M.D.orderedHall σ (σ.comp present.some.toRingHom) (TraceCharts.fibre_point_spreadChart present.some)

abbrev cageAt : Cage (a.hallAt M present) := M.line

/-- A comparison over the selected lift. Its stored interpolation
request lets us keep this precise moving chart at the later steps. -/
structure LiftData (J₁ : Hall) (C₁ : Cage J₁) (φ : J₁.A →+* a.T)
    (ordinary kept : Prop) where
  g : Hom J₁ a.J
  hg : φ.comp g.ψ = a.ψ
  cage : C₁ = a.C.pull g
  r : Pass C₁.W a.C.W
  base : a.C.baseHom.comp r.toHom = g.comp C₁.baseHom
  par : r.ψ a.C.w = C₁.w
  aux : ordinary
  extra : kept

abbrev OnChart :=
  a.LiftData (a.hallAt M present) (a.cageAt M present) M.D.incl (M.line.aux = 1)
    (∀ v ∈ (chart_request (H := B) σ (endpoints B.ring)).choose, v ∈ Set.range M.A.incl)

variable [Algebra.IsAlgebraic ℚ k]

/-- Follow `SeedSystems.exists_line` with the empty vertex list.
In `exists_lineModel_over` include the finite set from `chart_request`
in the first coefficient request, as in `atCentre_kept`. Use
`exists_pass_of_eq_pull` and injectivity of the inclusion to read
the normalized auxiliary point. -/
theorem chart_for_stops (aux : a.Q.aux = 1) (present : Nonempty B.Fibre) :
    ∃ M : a.EmptyModel, Nonempty (a.OnChart M present) := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra a.J.E a.J.A).FG)
  let F₀ := a.J.E.comap σ.toRatAlgHom
  have hF₀ (x : k) : x ∈ F₀ ↔ σ x ∈ a.J.E := Iff.rfl
  have : FiniteDimensional ℚ F₀ :=
    FiniteDimensional.of_injective
      ({ toFun := fun x => (⟨σ (x : k), (hF₀ x).1 x.2⟩ : a.J.E)
         map_add' := fun x y => Subtype.ext (map_add σ (x : k) y)
         map_smul' := fun c x => Subtype.ext (map_rat_smul σ c (x : k)) } :
        F₀ →ₗ[ℚ] a.J.E)
      (fun x y h => Subtype.ext (σ.injective (congrArg Subtype.val h)))
  let req := chart_request (H := B) σ (endpoints B.ring)
  obtain ⟨M, hF, extra, hD⟩ := exists_lineModel_over F₀ B.spreadChart_etale
    a.etale a.fixed a.Q 0 (Empty.elim : Empty → B.ring) req.choose req.choose_spec.1
    (a.ψ '' (s : Set a.J.A)) (s.finite_toSet.image _)
  have hc : ∀ x : a.J.E, ∃ b : M.A.F, σ b = x ∧
      a.ψ (algebraMap a.J.E a.J.A x) =
        a.lift (Polynomial.C (B.spreadChart (MvPolynomial.C (b : k)))) := by
    intro x
    obtain ⟨b, hb, hψ⟩ := a.const x
    exact ⟨⟨b, hF ((hF₀ b).2 (by rw [hb]; exact x.2))⟩, hb, hψ⟩
  obtain ⟨g₀, hg₀, hle, hcomm⟩ := M.D.exists_descend σ a.J a.ψ s hs hD hc
  let g : Hom (a.hallAt M present) a.J := ⟨g₀, hle, hcomm⟩
  have cage : a.cageAt M present = a.C.pull g :=
    M.line_eq_map a.C a.ψ g₀ hg₀ a.line_eq
  obtain ⟨r, base, par⟩ := exists_pass_of_eq_pull a.C (a.cageAt M present) g cage
  refine ⟨M, ⟨⟨g, hg₀, cage, r, base, par, ?_, extra⟩⟩⟩
  exact M.D.inj (M.aux_eq.trans (aux.trans (map_one M.D.incl).symm))

variable {a M present} (h : a.OnChart M present)
    {e : Setup l} {n d det : ℕ}

abbrev Frame (n det : ℕ) :=
  NamedFrame V₀ (fun j => (a.legs.arm j).comp h.r) (π := id)
    (canonical (H := a.hallAt M present) M.line)
    n det (n.factorial * (n + 1) ^ n)

/-- The input kept by `Assembly.tower_shadow`, with the two loop
systems at the original anchor. -/
structure Loops {E : Type} [CommRing E] {g : ℕ} {f₀ : MvPolynomial (Fin g) k →+* E}
    (a : CodeSeed σ f₀ V₀) (n det : ℕ) where
  d : ℕ
  front : ColumnLoops V₀ d
  back : ColumnLoops V₀.dual d
  δ : ℝ
  clear : ∀ j, ClearLoops (O₀.B j) (fun i => Sum.elim front.path back.path i j) δ
  shadow : Shadows a.formula {a.J.a ∘ a.u}
    (tupleLoops a.line.centre (Sum.elim front.path back.path)) δ
  anti : ∀ x, IteratedPeriods.Antipodal V₀.B 0 (V₀.F x)
  cost : d ≤ n
  bright : V₀.CenteredVariation d
  value : front.M.det.natAbs = det

/-- Move the chosen loop pair, retaining both the original determinant
and the full pullback tower. Obtain the old anchor on this chart by
`point_on_line` and apply `CodeSeed.named` with the canonical placement.
Eliminate the determinant equality before fixing the frame. -/
theorem frame_for_stops [Nonempty I₀] (p₀ : a.Loops n det) :
    ∃ G : Frame h n det,
      ∀ (cov : IsCoveringMap (id : (a.hallAt M present).Pt → _))
        {Tag : Type} (W : Tag → Set (a.hallAt M present).Pt),
        (⟨(G.cover cov W).C.W, (G.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
          ⟨(a.cageAt M present).W,
            (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm)).pull h.r⟩ := by
  have pt : ∃ x : (a.hallAt M present).Pt, h.g.pt x = a.J.a :=
    a.point_on_line (B := B) (Z := Empty) (x := Empty.elim) M
      (z := σ.comp present.some.toRingHom) (TraceCharts.fibre_point_spreadChart present.some)
      h.g h.hg
  have mark := a.named (J₁ := a.hallAt M present) (C₁ := a.cageAt M present)
    h.g pt.choose pt.choose_spec h.r h.cage h.base h.par (π := id)
    (canonical (H := a.hallAt M present) M.line) p₀.front p₀.back p₀.clear p₀.shadow
    p₀.anti p₀.cost p₀.bright
  let fits (c : ℕ) : Prop :=
    ∃ G : Frame h n c,
      ∀ (cov : IsCoveringMap (id : (a.hallAt M present).Pt → _))
        {Tag : Type} (W : Tag → Set (a.hallAt M present).Pt),
        (⟨(G.cover cov W).C.W, (G.cover cov W).toSeedFrames⟩ : Σ J, SeedFrames J) =
          ⟨(a.cageAt M present).W,
            (SeedFrames.ofIntegral (composite_integral V₀ a.legs.arm)).pull h.r⟩
  exact (congrArg fits p₀.value).mp mark

end CodeSeed
end
end SectionConjecture.LogBound.TorusSelection.Coverage
