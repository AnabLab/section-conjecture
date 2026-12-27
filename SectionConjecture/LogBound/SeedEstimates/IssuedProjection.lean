import SectionConjecture.LogBound.SeedEstimates.IssuedRadius

/-!
# Project one path throughout the issued disk

Trmark 190–207 and 397–425. The inequalities are at the slopes
issued to the number field, while the markings, horizontal maps and
paths are read at the prescribed embedding of the algebraic closure.
Keep the cusp variable nonzero at both ends.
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
    {D : ℕ} {v : Emb qbar} {z w : p.A → completedAt v.base}

structure IssuedPair (p : Wire b ℓ σ) (ψ : K →+* qbar) (D : ℕ) (v : Emb qbar)
    (z w : p.A → completedAt v.base) : Prop where
  cover : ↑p.routeTest ⊆ Set.range ψ
  inputs : p.InputsOver ψ
  first (j) : ‖z j‖ < rad p.e (p.issuedSlope ψ D v) j
  first_ne : z (p.s.ι none) ≠ 0
  last (j) : ‖w j‖ < rad p.e (p.issuedSlope ψ D v) j
  last_ne : w (p.s.ι none) ≠ 0

/-- The only strict inequalities needed for this pair are those of
the terminal tuple. -/
theorem issued_off_pole (cover : ↑p.routeTest ⊆ Set.range ψ) (inputs : p.InputsOver ψ)
    (hw : ∀ j, ‖w j‖ < rad p.e (p.issuedSlope ψ D v) j) (ne : w (p.s.ι none) ≠ 0) :
    p.IssuedPair ψ D v (p.cuspStart w) w := by
  refine ⟨cover, inputs, fun j => ?_, by simpa [cuspStart] using ne, hw, ne⟩
  by_cases e : j = p.s.ι none
  · subst j
    simpa [cuspStart] using hw (p.s.ι none)
  · rw [cuspStart, Pi.single_eq_of_ne e, norm_zero]
    exact Real.exp_pos _

namespace IssuedPair

variable (a : p.IssuedPair ψ D v z w)
local notation "C₀" => (absoluteRing v.cHom z ⊓ absoluteRing v.cHom w)
local notation "V" => Fin (p.r.n + 1)

/-- Keep the actual algebra map on every vertex algebra. -/
def sheet (a : p.IssuedPair ψ D v z w) (i : V) : p.M.F.A →+* ↥C₀ :=
  (p.marks i).codRestrict C₀ fun y => And.intro
    (p.issued_absolute ψ a.cover a.inputs D v a.first a.first_ne i y)
    (p.issued_absolute ψ a.cover a.inputs D v a.last a.last_ne i y)

def vertex (i : V) : p.S.C.B →+* ↥C₀ :=
  (a.sheet i).comp (algebraMap p.S.C.B p.M.F.A)

theorem vertex_base (i : V) (x : p.S.A) :
    (a.vertex i (algebraMap p.S.A p.S.C.B x)).val = p.s.run (p.U.baseSeries p.M.q x) := by
  change p.s.run ((p.γ i).1 (algebraMap p.S.C.B p.M.F.A
    (algebraMap p.S.A p.S.C.B x))) = _
  rw [(p.γ i).2.base]

variable {R I : Type} [CommRing R] (φ : R →+* p.S.A) (u : I → Rˣ)
    (start : p.HorizontalCentre z) {N : ℕ}
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w)

def chart (start : p.HorizontalCentre z)
    (paid : PaidUnits p.U p.M N (fun i => Units.map φ.toMonoidHom (u i)) p.w) :
    ChartEnd u (p.M.q.comp φ) v.cHom p.A where
  e := p.e
  h := p.issuedSlope ψ D v
  z := z
  w := w
  first := a.first
  last := a.last
  ρ := ((a.vertex 0).comp (algebraMap p.S.A p.S.C.B)).comp φ
  centre x := by
    change eval v.cHom z (a.vertex 0 (algebraMap p.S.A p.S.C.B (φ x))).val = _
    rw [a.vertex_base, start.eval_base]
    rfl
  g i := relative (p.unitRead φ u i)
  based i := based _ (p.unitRead_nonneg φ u i)
  bill := p.issued_motion ψ a.cover a.inputs D v φ u paid
  series i := (a.vertex_base 0 _).trans (p.unitRead_factor φ u i)

/-- Every vertex has the same horizontal series, before evaluation
and before either choice of roots. -/
theorem chart_read (x : R) (i : V) :
    ((a.chart φ u start paid).ρ x).val = p.s.run (p.U.baseSeries p.M.q (φ x)) ∧
    (a.chart φ u start paid).ρ x = a.vertex i (algebraMap p.S.A p.S.C.B (φ x)) :=
  ⟨a.vertex_base 0 _, Subtype.ext ((a.vertex_base 0 _).trans (a.vertex_base i _).symm)⟩

theorem chart_motion (i : I) :
    (a.chart φ u start paid).g i = up ψ (p.motion φ u ψ i) :=
  (p.motion_up φ u ψ a.cover a.inputs i).symm

variable (τ : completedAt v.base →+* ℂ)

/-- Choose one path over the intersection of the two rings of
convergence. At every vertex it carries every initial section by
the same translate at both ends. -/
theorem at_vertices [ConnectedSpace (PrimeSpectrum p.S.C.B)] :
    let x := atParameter τ (show C₀ ≤ absoluteRing v.cHom z from inf_le_left)
    let y := atParameter τ (show C₀ ≤ absoluteRing v.cHom w from inf_le_right)
    ∀ (q : Line x y) (i : V) (t : Sol (x.comp (a.vertex i)) p.M.F.A), ∃! g : p.M.G,
      (∀ y, τ (eval v.cHom z (p.M.F.push g (p.marks i) y)) = t y) ∧
      (∀ y, τ (eval v.cHom w (p.M.F.push g (p.marks i) y)) =
        sol (restrictLine (a.vertex i) q) t y) := by
  intro x y q i t
  let s : Sol (a.vertex i) p.M.F.A := ⟨a.sheet i, fun _ => rfl⟩
  have : IsDomain (Puiseux p.A qbar) := CompositeHeights.coreDomain p.A qbar
  obtain ⟨g, ⟨hx, hy⟩, hu⟩ := transport_translate (restrictLine (a.vertex i) q) p.M.F s
    (restrictLine_sol (a.vertex i) x y q p.M.F.A s) t
  exact ⟨g, ⟨DFunLike.congr_fun hx, DFunLike.congr_fun hy⟩,
    fun k hk => hu k ⟨Sol.ext hk.1, Sol.ext hk.2⟩⟩

/-- The charts on all the vertices are restrictions of the same
path as the one used to read the two root tuples. -/
theorem project_vertex (q : (a.chart φ u start paid).Above τ) (i : V) :
    HEq ((a.chart φ u start paid).project τ q)
      (restrictLine φ (restrictLine (algebraMap p.S.A p.S.C.B) (restrictLine (a.vertex i) q))) := by
  let E := a.chart φ u start paid
  have he : E.ρ = ((a.vertex i).comp (algebraMap p.S.A p.S.C.B)).comp φ :=
    RingHom.ext fun x => (a.chart_read φ u start paid x i).2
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

end IssuedPair
end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire
