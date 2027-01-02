import SectionConjecture.LogBound.PlaneAnchor.LineReturn
import SectionConjecture.LogBound.PlaneAnchor.MeasureTrace
import SectionConjecture.LogBound.PlaneAnchor.ReturnCoordinates

/-!
# The finite part of the specified return

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The integration
path is the one on the normalization in the statement. If the trace
is closed on the joining line, identify its two ends by normalizing
the projective representatives in the common affine chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems
open PlaneTest PlaneEquation IncidenceSpread

private theorem affine_unique {q : CP (Fin 3)} {x y : Fin 2 → ℂ}
    (hx : PSpace.Rep q ![x 1, 1, x 0]) (hy : PSpace.Rep q ![y 1, 1, y 0]) :
    x = y := by
  have c : PSpace.InChart q 1 := hx.inChart_iff.mpr (by simp)
  have e (j) := (hx.mul_normVec c j).symm.trans (by simpa using hy.mul_normVec c j)
  funext i
  fin_cases i
  · simpa using e 2
  · simpa using e 0

namespace IncidenceSpread.Return

variable {H : Hall} {I : IncidenceSpread H} {s : H.Mark}
    {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}
    {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {F : Node.Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : FormPoly} {a : ι → ℂ × ℂ}

local notation "base₀" => H.seat (H.loc s)

/-- Retain the subdivision on the original normalization path and,
if present, the subdivision on the closing path. -/
def Subdivided (R : I.Return s view) {z : I.Z.pt base₀} (δ : Path z z)
    (T : Node.TraceCharts F p a B w P Q) (E : PeriodBlock J (0 : ℂ) id (0 : ℂ)) : Prop :=
  ∃ (h : ∀ t : unitInterval, F.central (p, (R.xy t 0, R.xy t 1)) = 0)
    (D : T.Subdivision R.xy h),
    ((∀ t, δ t = R.atZ t) ∧ R.xy 1 = R.xy 0 ∧ E = D.block) ∨
      ∃ (y : I.Z.pt base₀) (u : Path z y) (v : Path y z) (x : ℝ → ℂ)
        (hl : ∀ t : unitInterval, F.central (p, (x t, 0)) = 0)
        (L : T.Subdivision (fun t => ![x t, 0]) hl),
        (∀ t, u t = R.atZ t) ∧ ContDiffOn ℝ 1 x (Set.Icc 0 1) ∧
        (∀ t : unitInterval, PSpace.Rep (view (v t)) ![0, 1, x t]) ∧ δ = u.trans v ∧
        R.xy 1 = ![x 0, 0] ∧ R.xy 0 = ![x 1, 0] ∧ E = PeriodBlock.pack ![D.block, L.block]

set_option maxHeartbeats 400000 in
/-- Read a finite trace as an actual ordered list of blocks with the
required finite part, including at the two attachment points. -/
theorem FiniteTrace.measured [FiniteDimensional ℂ S] [FiniteDimensional ℂ G] [Finite ι]
    {R : I.Return s view} {z : I.Z.pt base₀} {δ : Path z z} (closed : R.FiniteTrace δ)
    (T : Node.TraceCharts F p a B w P Q)
    (smooth : ContDiffOn ℝ 1 (fun t => (R.xy t 0, R.xy t 1)) (Set.Icc 0 1))
    (curve : ∀ q x y, PSpace.Rep (view q) ![y, 1, x] → F.central (p, (x,y)) = 0)
    (line : ∀ z : ℂ, eval ![z, 0] P = 0) :
    ∃ E, R.Subdivided δ T E ∧ (fun j => E.total j 0) ⬝ᵥ w = R.integral P Q := by
  have ha (t : unitInterval) : PSpace.Rep (view (R.atZ t)) ![R.xy t 1, 1, R.xy t 0] :=
    R.affine t
  have h (t : unitInterval) : F.central (p, (R.xy t 0, R.xy t 1)) = 0 :=
    curve _ _ _ (ha t)
  rcases closed with he | ⟨y, u, v, x, hu, hx, hv, rfl⟩
  · have eq : R.atZ 1 = R.atZ 0 := by
      rw [← he, ← he, Path.source, Path.target]
    have rep := ha 1
    rw [eq] at rep
    have ends : R.xy 1 = R.xy 0 := affine_unique rep (ha 0)
    obtain ⟨D, read⟩ := T.measure_closed smooth h ends
    exact ⟨D.block, ⟨h, D, Or.inl ⟨he, ends, rfl⟩⟩, read⟩
  · have hv₀ : R.atZ 1 = v 0 := by rw [← hu, Path.target, Path.source]
    have hv₁ : R.atZ 0 = v 1 := by rw [← hu, Path.target, Path.source]
    have h₀ := ha 1
    have h₁ := ha 0
    rw [hv₀] at h₀
    rw [hv₁] at h₁
    have start : R.xy 1 = ![x 0, 0] := affine_unique (x := R.xy 1) (y := ![x 0, 0]) h₀ (hv 0)
    have stop : R.xy 0 = ![x 1, 0] := affine_unique (x := R.xy 0) (y := ![x 1, 0]) h₁ (hv 1)
    have hl (t : unitInterval) : F.central (p, (x t, 0)) = 0 := curve _ _ _ (hv t)
    have hc : ContDiffOn ℝ 1 x (Set.Icc 0 1) :=
      hx.contDiffOn_of_completeSpace.mono (Set.subset_univ _)
    obtain ⟨D, L, read⟩ := T.measure_join smooth h hc hl line start stop
    exact ⟨_, ⟨h, D, Or.inr ⟨y, u, v, x, hl, L, hu, hc, hv, rfl, start, stop, rfl⟩⟩, read⟩

end IncidenceSpread.Return

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) (s : J.Mark)

/-- The central equation used on all legs of the trace, including
its finite closing arc. -/
theorem trace_equation (b : Terms d → J.A) (q : r.I.Z.pt (J.seat (J.loc s))) (x y : ℂ)
    (hq : PSpace.Rep ((r.face e).view s q) ![y, 1, x]) :
    (analyticPencil (fun _ : ℂ => J.eval s) (r.p.ψ ∘ W.a) b).central (0,(x,y)) = 0 := by
  have h := (point_iff _ _ hq).mp (r.planeView_mem (J.loc s) q)
  rw [Sp.toRingHom_pt, eval₂_id] at h
  exact h

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative
