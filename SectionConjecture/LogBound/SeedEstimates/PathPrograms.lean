import SectionConjecture.LogBound.SeedEstimates.Program

/-!
# Programs from marked paths, with the plan's labels and coordinates

Row S3 of the log bound work list (#2098). A `Program` is issued from
marked paths on every wire of a given plan. The label type `B` and the
coordinate type `ι` are the plan's own, so that along the outer height
index they stay the same, as the defect bound `HodgeState.still` needs.

* `Program.ofPaths`: the program whose mesh is `pathMesh r` for marked
  path families `r` on the plan's bands. Its labels, coordinates, plan and
  sampling product are definitionally the given ones.
* `Program.ofPaths_signal`: under absolute convergence the wire signal is
  the evaluated gate of the path, at every index.
* `scalar_programs`: the scalar program from fitted Tate routes, via
  `install_cusps`, with `mesh = tateMesh paths` by `rfl` and convergence.
* `MovingPoints.install`: a conditional construction of marked paths from
  two-variable vertex points with algebraic coefficients, given the
  elementary step bounds for every pair and per-vertex prices.
  `MovingPoints.fresh_of` reduces the step bounds to tags with one field,
  prices and agreement on base functions, as `CuspRoute.fresh` does.

The moving application is not covered by `MovingPoints`. With the remaining
complex phases of the actual leaf frozen, the coefficients need not stay
algebraic. That case keeps the full algebraic family through substitution
and evaluation and needs a parallel calibration over `ℂ`.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Transport Adapter Puiseux MarkedCharts MovingGates
open BoundaryCosts.Physical
open scoped Grid Alphabet

variable {k η J ε : ℝ} {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {R : B → ℕ → Type} {N : ℕ} {Y : Type} [PeriodBounds.Alphabet Y] [AddCommGroup Y]
    {K : Type} [Field K] [NumberField K]

namespace Program

variable (k η) in
/-- Issue a program on the given plan whose mesh consists of the marked
paths `r`. The labels `B` and coordinates `ι` are kept as given. -/
def ofPaths (p : Plan R N) (m : SampleProduct ι R Y) (q : Probe Y) (t : ℝ) (temp : Therm)
    (A : ℝ) (budget : Budget ι N temp.width J A ε) (ℓ : PrescribedBranch K) (φ : K →+* qbar)
    (σ : qbar →+* ℂ) (P : Pool) (o : Extras) (d : ℕ)
    (r : ∀ z, MarkedPath.Family P o d (band ι p z)) : Program k η J ε where
  B := B
  ι := ι
  R := R
  N := N
  p := p
  Y := Y
  m := m
  q := q
  t := t
  temp := temp
  A := A
  budget := budget
  K := K
  ℓ := ℓ
  φ := φ
  σ := σ
  P := P
  o := o
  d := d
  mesh := pathMesh r

variable (p : Plan R N) (m : SampleProduct ι R Y) (q : Probe Y) (t : ℝ) (temp : Therm)
    (A : ℝ) (budget : Budget ι N temp.width J A ε) (ℓ : PrescribedBranch K) (φ : K →+* qbar)
    (σ : qbar →+* ℂ) (P : Pool) (o : Extras) (d : ℕ)
    (r : ∀ z, MarkedPath.Family P o d (band ι p z))

@[simp] theorem ofPaths_ι : (ofPaths k η p m q t temp A budget ℓ φ σ P o d r).ι = ι := rfl

@[simp] theorem ofPaths_R : (ofPaths k η p m q t temp A budget ℓ φ σ P o d r).R = R := rfl

theorem ofPaths_mesh :
    (ofPaths k η p m q t temp A budget ℓ φ σ P o d r).mesh = pathMesh r := rfl

/-- The wire signal of the issued program is the evaluated gate of
its path, before any limit, once the markings converge absolutely. -/
theorem ofPaths_signal (hr : ∀ z, MarkedPath.Converges (r z) σ ℓ.S) (z : B × Fin N) :
    ((ofPaths k η p m q t temp A budget ℓ φ σ P o d r).mesh z).signalAt σ ℓ.S =
      MarkedPath.reading (r z) (hr z) :=
  MarkedPath.signal_eq (r z) (hr z)

end Program

/-- The scalar program of S5 from fitted Tate routes, one on each wire of
the plan. The offsets are chosen before the pool, as in `install_cusps`.
The mesh is the Tate mesh of the installed paths by `rfl`, so `Paired.cusp`
holds, and every path converges at the evaluation points. -/
theorem scalar_programs (p : Plan R N) (v : B × Fin N → CuspRoute Unit)
    (laws : ∀ z, (v z).M.frame.Laws) {w : ∀ z, Ink (v z).U.Var}
    (lit : ∀ z, Lit (w z) (v z).r (v z).γ) :
    ∃ o : Extras, ∀ (P : Pool),
      (∀ z, P.e = (v z).M.e) → (∀ z, 10 * ((v z).C + 1) ≤ P.tax) →
      (∀ z a, (w z).s a ≤ P.w.z a) →
      ∀ (E : Extras), o ≤ E → ∀ (d : ℕ), (∀ z, 1 + (v z).r.n + 1 + 8 ≤ d) →
      ∀ (ρ : ∀ z l i, (v z).M.G →* Equiv.Perm ((band ι p z).area l i))
        (s : ∀ z l i, Fin ((v z).r.n + 1) → Equiv.Perm ((band ι p z).area l i)),
      ∃ paths : ∀ z, CuspPath.Family P E d (band ι p z),
        (∀ z l i, (paths z l i).toCuspRoute = (v z).labels (ρ z l i) (s z l i)) ∧
        ∀ (m : SampleProduct ι R Y) (q : Probe Y) (t : ℝ) (temp : Therm) (A : ℝ)
          (budget : Budget ι N temp.width J A ε) (ℓ : PrescribedBranch K) (φ : K →+* qbar)
          (σ : qbar →+* ℂ), P.Aired σ ℓ.S →
          (Program.ofPaths k η p m q t temp A budget ℓ φ σ P E d
            (fun z => CuspPath.paths (paths z))).mesh = tateMesh paths ∧
          ∀ z, MarkedPath.Converges (CuspPath.paths (paths z)) σ ℓ.S := by
  obtain ⟨o, h⟩ := install_cusps v laws lit
  refine ⟨o, fun P he tax rate E hE d hd ρ s => ?_⟩
  obtain ⟨r, hr, conv⟩ := h P he tax rate E hE d hd (fun z => band ι p z) ρ s
  exact ⟨r, hr, fun m q t temp A budget ℓ φ σ air => ⟨rfl, conv σ ℓ.S air⟩⟩

/-- Two-variable vertex points with algebraic coefficients on one label
set, together with a route supplying the number of steps and the shears.
This applies to algebraic paths only. It is not a description of every
slice of the moving routes, whose evaluated coefficients need not be
algebraic once the remaining complex phases are frozen. -/
structure MovingPoints (X : Type) where
  S : Bottom
  M : MarkedChart S
  ρ : M.G →* Equiv.Perm X
  r : Route S X
  point : Fin (r.n + 1) → (M.F.A →+* Puiseux Bool qbar)
  C : ℕ

namespace MovingPoints

variable {X : Type} [Fintype X] [DecidableEq X] (v : MovingPoints X)

/-- The marked path of the points on the depth `d` and pool `P`, given
the elementary bounds for the two adjacent steps. -/
def path {P : Pool} {o : Extras} {d : ℕ} (depth : 1 + v.r.n + 1 + 8 ≤ d)
    (bits : ∀ D (i j : Fin (v.r.n + 1)),
      P.bits o D (step HahnSeries.C v.ρ D (v.C * D) (v.point i) (v.point j))) :
    MarkedPath P o d X where
  S := v.S
  M := v.M
  ρ := v.ρ
  n := v.r.n
  depth := depth
  shear := v.r.shear
  γ := v.point
  C := v.C
  forth D i := bits D i.castSucc i.succ
  back D i := bits D i.succ i.castSucc

/-- Reuse the same points with another label action and other shears. -/
def labels {Z : Type} (ρ : v.M.G →* Equiv.Perm Z) (s : Fin (v.r.n + 1) → Equiv.Perm Z) :
    MovingPoints Z where
  S := v.S
  M := v.M
  ρ := ρ
  r := v.r.withShear s
  point := v.point
  C := v.C

omit [Fintype X] [DecidableEq X] in
/-- The moving step bounds as in `CuspRoute.fresh`: from tags of the steps
with one field, prices of the points, and agreement of the points on the
base functions. The clip bound comes from `clip_steps`. -/
theorem fresh_of (good : Pool → Prop) (laws : v.M.frame.Laws)
    (tags : ∃ (f : CompositeHeights.Fare) (t : Finset qbar), ∀ P, good P →
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (ρ : v.M.G →* Equiv.Perm Z) (D : ℕ)
        (i j : Fin (v.r.n + 1)),
        CompositeHeights.Tag P.w P.e (f + P.w.tick (P.tax * D))
          (step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)) ∧
        ∀ {K : Type} [Field K] [NumberField K] (φ : K →+* qbar), ↑t ⊆ Set.range φ →
          OnM φ (step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)))
    (priced : ∀ P, good P → ∀ i, Priced P (v.point i))
    (same : ∀ i j a,
      v.point i (Jet.origin v.S.C v.M.F a) = v.point j (Jet.origin v.S.C v.M.F a)) :
    ∃ o : Extras, ∀ P, good P →
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (ρ : v.M.G →* Equiv.Perm Z) (D : ℕ)
        (i j : Fin (v.r.n + 1)),
        P.bits o D (step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)) := by
  obtain ⟨f, t, ht⟩ := tags
  obtain ⟨L, clip⟩ := clip_steps laws
  refine ⟨(f, t, L), ?_⟩
  intro P hP Z _ _ ρ D i j
  obtain ⟨tag, fixed⟩ := ht P hP ρ D i j
  refine ⟨tag, fixed, fun σ γ an wet _ => ?_⟩
  exact clip (priced P hP i) (priced P hP j) (same i j) ρ D (v.C * D) σ γ an wet

omit [Fintype X] [DecidableEq X] in
/-- **Moving install.** Suppose one set of offsets `o` gives the
elementary step bounds for every pair of points, every label action and
every mode count, on every pool satisfying `good`, and the points are
priced on such pools. Then the points give a marked path family on every
wire band, with the route's shears replaced by any chosen ones, and the
family converges wherever the pool is aired. -/
theorem install (good : Pool → Prop)
    (fresh : ∃ o : Extras, ∀ P, good P →
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (ρ : v.M.G →* Equiv.Perm Z) (D : ℕ)
        (i j : Fin (v.r.n + 1)),
        P.bits o D (step HahnSeries.C ρ D (v.C * D) (v.point i) (v.point j)))
    (priced : ∀ P, good P → ∀ i, Priced P (v.point i)) :
    ∃ o : Extras, ∀ (P : Pool), good P →
      ∀ (E : Extras), o ≤ E → ∀ (d : ℕ), 1 + v.r.n + 1 + 8 ≤ d →
      ∀ (L : TensorBand) (ρ : ∀ l i, v.M.G →* Equiv.Perm (L.area l i))
        (s : ∀ l i, Fin (v.r.n + 1) → Equiv.Perm (L.area l i)),
      ∃ r : MarkedPath.Family P E d L,
        (∀ l i, ∃ hd bits, r l i = (v.labels (ρ l i) (s l i)).path hd bits) ∧
        ∀ σ S, P.Aired σ S → MarkedPath.Converges r σ S := by
  obtain ⟨o, h⟩ := fresh
  refine ⟨o, fun P hP E hE d hd L ρ s => ?_⟩
  let r : MarkedPath.Family P E d L := fun l i =>
    (v.labels (ρ l i) (s l i)).path hd (fun D a b => (h P hP (ρ l i) D a b).mono hE)
  refine ⟨r, fun l i => ⟨_, _, rfl⟩, ?_⟩
  intro σ S air θ l i j y
  exact ((priced P hP j).interior (air.lake θ).wet y).1

end MovingPoints

end
end SectionConjecture.LogBound.SeedEstimates
