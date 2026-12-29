import SectionConjecture.LogBound.SeedEstimates.IssuedProjection
import SectionConjecture.LogBound.PointRoots.Rename
import SectionConjecture.LogBound.TateSeeds.Rename

/-!
# One parameter ring for all the wires of a calculation

Trmark 397–425. Each actual wire can have its own indexing. Insert
the variables in the prescribed positions before projecting paths.
The convergence ring then depends only on the two arguments and the
embedding, even for different vertex algebras or variable placements.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds Transport PeriodCalibration
open DiagramBounds FourierGates VolumeComparison Puiseux Arith MovingGates
open MarkedCharts.LevelFactors EtalePathAction PointEndpoint
open scoped Grid Alphabet

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {p : Wire b ℓ σ} {K : Type} [Field K] [NumberField K] {ψ : K →+* qbar}
    {D : ℕ} {v : Emb qbar} {J : Type} [Fintype J] {j : p.A ↪ J}
    {e : J → ℕ+} {h : J → ℝ} {z w : J → completedAt v.base}

/-- Both endpoints on the shared variables and the local bounds at
the chosen number field, with no extra change of the starting sheet. -/
structure Placed (p : Wire b ℓ σ) (ψ : K →+* qbar) (D : ℕ) (v : Emb qbar)
    (j : p.A ↪ J) (e : J → ℕ+) (h : J → ℝ) (z w : J → completedAt v.base) : Prop where
  orders : e ∘ j = p.e
  slope : p.issuedSlope ψ D v ≤ h ∘ j
  first : ∀ l, ‖z l‖ < rad e h l
  last : ∀ l, ‖w l‖ < rad e h l
  initial : p.HorizontalCentre (z ∘ j)
  both : p.IssuedPair ψ D v (z ∘ j) (w ∘ j)

namespace Placed

variable (a : p.Placed ψ D v j e h z w)
local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w)
local notation "V" => Fin (p.r.n + 1)

/-- Rename the whole section before evaluating at either argument. -/
def sheet (a : p.Placed ψ D v j e h z w) (i : V) : p.M.F.A →+* ↥C₀ :=
  ((rename j).comp (p.marks i)).codRestrict C₀ fun y => And.intro
    ((absolute_rename ..).mpr (a.both.sheet i y).property.1)
    ((absolute_rename ..).mpr (a.both.sheet i y).property.2)

def vertex (i : V) : p.S.C.B →+* ↥C₀ :=
  (a.sheet i).comp (algebraMap p.S.C.B p.M.F.A)

theorem vertex_base (i : V) (x : p.S.A) :
    (a.vertex i (algebraMap p.S.A p.S.C.B x)).val =
      rename j (p.s.run (p.U.baseSeries p.M.q x)) :=
  congrArg (rename j) (a.both.vertex_base i x)

variable {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ) {N : ℕ}
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)

include a paid in
theorem charge (i : I) :
    Bill e v.base (v.cHom.comp ψ) h 0 (-10 * wild v.base N) (rename j (p.motion φ u ψ i)) := by
  apply PointRoots.bill_rename
  rw [a.orders]
  have hp := (p.wireBudget ψ D).h_nonneg v.base (v.cHom.comp ψ)
  exact (p.motion_bill φ u paid ψ a.both.cover a.both.inputs D v.base (v.cHom.comp ψ) i).mono
    a.slope (hp.trans a.slope) le_rfl le_rfl

/-- The chart used for both root choices and the ordered vertex list. -/
def chart (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w) :
    ChartEnd u (p.M.q.comp φ) v.cHom J where
  e := e
  h := h
  z := z
  w := w
  first := a.first
  last := a.last
  ρ := ((a.vertex 0).comp (algebraMap p.S.A p.S.C.B)).comp φ
  centre x := by
    change eval v.cHom z (a.vertex 0 (algebraMap p.S.A p.S.C.B (φ x))).val = _
    rw [a.vertex_base, eval_rename, a.initial.eval_base]
    rfl
  g i := up ψ (rename j (p.motion φ u ψ i))
  based i := by
    rw [FullRows.up_rename, p.motion_up φ u ψ a.both.cover a.both.inputs]
    exact PointRoots.based_rename j (based _ (p.unitRead_nonneg φ u i))
  bill i := FullRows.quote_map_up ψ v.cHom
    ((a.charge φ u paid i).mono_b
      (show -10 * wild v.base N ≤ 0 by have := wild_nonneg v.base N; linarith)).quote
  series i := by
    refine (a.vertex_base 0 _).trans ?_
    change rename j (p.unitRead φ u i) = _
    rw [p.unitRead_factor φ u, map_mul, rename_C, map_add, map_one, FullRows.up_rename,
      p.motion_up φ u ψ a.both.cover a.both.inputs]
    rfl

theorem chart_read (x : R) (i : V) :
    ((a.chart φ u paid).ρ x).val = rename j (p.s.run (p.U.baseSeries p.M.q (φ x))) ∧
    (a.chart φ u paid).ρ x = a.vertex i (algebraMap p.S.A p.S.C.B (φ x)) :=
  ⟨a.vertex_base 0 _, Subtype.ext ((a.vertex_base 0 _).trans (a.vertex_base i _).symm)⟩

variable (τ : completedAt v.base →+* ℂ)

/-- Use one path for all placements on this same ring of
convergence. Each vertex uses its own initial section and
the same translate at both ends. -/
theorem at_vertices [ConnectedSpace (PrimeSpectrum p.S.C.B)] :
    let x := atParameter τ (show C₀ ≤ absoluteRing v.cHom z from inf_le_left)
    let y := atParameter τ (show C₀ ≤ absoluteRing v.cHom w from inf_le_right)
    ∀ (q : Line x y) (i : V) (t : Sol (x.comp (a.vertex i)) p.M.F.A), ∃! g : p.M.G,
      (∀ y, τ (eval v.cHom z (rename j (p.M.F.push g (p.marks i) y))) = t y) ∧
      (∀ y, τ (eval v.cHom w (rename j (p.M.F.push g (p.marks i) y))) =
        sol (restrictLine (a.vertex i) q) t y) := by
  intro x y q i t
  let s : Sol (a.vertex i) p.M.F.A := ⟨a.sheet i, fun _ => rfl⟩
  have : IsDomain (Puiseux J qbar) := CompositeHeights.coreDomain J qbar
  obtain ⟨g, ⟨hx, hy⟩, hu⟩ := transport_translate (restrictLine (a.vertex i) q) p.M.F s
    (restrictLine_sol (a.vertex i) x y q p.M.F.A s) t
  exact ⟨g, ⟨DFunLike.congr_fun hx, DFunLike.congr_fun hy⟩,
    fun k hk => hu k ⟨Sol.ext hk.1, Sol.ext hk.2⟩⟩

/-- After the placement, every vertex still projects to the
path as the one used to read the two root tuples. -/
theorem project_vertex (q : (a.chart φ u paid).Above τ) (i : V) :
    HEq ((a.chart φ u paid).project τ q)
      (restrictLine φ (restrictLine (algebraMap p.S.A p.S.C.B) (restrictLine (a.vertex i) q))) := by
  let E := a.chart φ u paid
  have he : E.ρ = ((a.vertex i).comp (algebraMap p.S.A p.S.C.B)).comp φ :=
    RingHom.ext fun x => (a.chart_read φ u paid x i).2
  have aux {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
      (f : R →+* A) (l : A →+* B) (j : B →+* T) (k : R →+* T)
      (e : k = (j.comp l).comp f)
      {x y : T →+* ℂ} {c : R →+* ℂ} (h : x.comp k = c) (d : Line x y) :
      HEq (fromBase h (restrictLine k d))
        (restrictLine f (restrictLine l (restrictLine j d))) := by
    subst c k
    rw [restrictLine_comp j, restrictLine_comp]
    rfl
  exact aux φ _ _ _ he (E.start τ) q

end Placed
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
