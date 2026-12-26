import SectionConjecture.LogBound.MovingGates.Vertical.Halo
import SectionConjecture.LogBound.MovingGates.Vertical.Gate
import SectionConjecture.LogBound.MovingGates.Vertical.Analytic
import SectionConjecture.LogBound.MovingGates.Eval
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold

/-!
# Evaluation of the path on a vertical circle

The intermediate vertices are regular sections of the spread
(trmark 163–184, [M] 7140–7179), held fixed along the line. Their
arcs are zero. Only the two occurrences of the initial marking have
the line increment as their arc. On the root circle of trcal 289–312,
evaluation gives a common fixed middle and the required lift on the rim.
-/

namespace SectionConjecture.LogBound.MovingGates.Vertical

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds MarkedCharts
open VolumeComparison Puiseux CompositeHeights DiagramBounds

variable {S : Bottom} {P : MarkedChart S} {n : ℕ}

/-- The two ends use the same formal sheet above the line increment.
Each interior marking has zero increment at its own vertex. -/
structure RimMarkings (e : ℕ+) (γ : Fin (n + 3) → P.F.A →+* Puiseux Bool qbar) : Prop where
  closed : γ (Fin.last (n + 2)) = γ 0
  initial : ∃ r : Reed S.m S.C S.c P.q P.F Polynomial.X e, γ 0 = r.π
  middle (j : Fin (n + 1)) :
    ∃ d : S.A, ∃ r : Reed S.m S.C d P.q P.F 0 e, γ j.castSucc.succ = r.π

variable {e : ℕ+} {σ : qbar →+* ℂ} {s : ℂ} {a : S.A →+* ℂ}
  {γ : Fin (n + 3) → P.F.A →+* Puiseux Bool qbar}

/-- At fixed horizontal coordinate, every absolutely convergent
evaluation gives the same interior markings. The power of the root
coordinate is the moving line increment. -/
theorem RimMarkings.realize (h : RimMarkings e γ) (ha : Tuning S.m P.q σ s a)
    {z z₀ : ℂ}
    (h₀ : ∀ i f, Absolute σ (fuse s z₀) (γ i f))
    (hz : ∀ i f, Absolute σ (fuse s z) (γ i f)) :
    let v := fun j : Fin (n + 1) => evalMarkings σ (fuse s z₀) h₀ j.castSucc.succ
    let δ := evalMarkings σ (fuse s z) hz
    (∀ i, (v i).comp (Jet.origin S.C P.F) = a) ∧ fixedMiddle v δ ∧
      fibreLit P a (a S.c) (z ^ e.val) (δ 0) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro j
    obtain ⟨d, r, hr⟩ := h.middle j
    have hrs : r.Safe σ s z₀ := by
      unfold Reed.Safe
      rw [← hr]
      exact h₀ j.castSucc.succ
    apply RingHom.ext
    intro x
    change eval σ (fuse s z₀) (γ j.castSucc.succ (Jet.origin S.C P.F x)) = a x
    rw [hr]
    exact hrs.hear_base ha x
  · apply RingHom.ext
    intro f
    simp only [evalMarkings_apply, h.closed]
  · intro j
    obtain ⟨d, r, hr⟩ := h.middle j
    have hrs : r.Safe σ s z := by
      unfold Reed.Safe
      rw [← hr]
      exact hz j.castSucc.succ
    have hrs₀ : r.Safe σ s z₀ := by
      unfold Reed.Safe
      rw [← hr]
      exact h₀ j.castSucc.succ
    apply RingHom.ext
    intro f
    simp only [evalMarkings_apply, hr]
    exact RingHom.congr_fun (Reed.Safe.hear_edge rfl hrs hrs₀) f
  · obtain ⟨r, hr⟩ := h.initial
    have hrs : r.Safe σ s z := by
      unfold Reed.Safe
      rw [← hr]
      exact hz 0
    have eq : evalMarkings σ (fuse s z) hz 0 = hrs.hear := by
      apply RingHom.ext
      intro f
      simp only [evalMarkings_apply, hr, Reed.Safe.hear_apply]
    rw [eq]
    refine ⟨RingHom.ext (hrs.hear_base ha), ?_⟩
    simpa only [Polynomial.eval₂_X, Jet.coord] using hrs.hear_line ha

/-- The arithmetic gate evaluated on the sampling circle is the gate
of the rim markings. Its interior list is obtained by evaluating once,
at vertical angle `1`. -/
theorem RimMarkings.sampled {p : Adapter.Pool} (h : RimMarkings p.e γ)
    (R : Bool → ℝ) (x : Circle) (ha : Tuning S.m P.q σ (horizontal R x) a)
    (converges : ∀ (θ : Circle) i f, Absolute σ (p.tint R (pair x θ)) (γ i f))
    {X : Type} [Fintype X] [DecidableEq X] (ρ : P.G → Equiv.Perm X) (D m : ℕ)
    (shear : Fin (n + 3) → Equiv.Perm X) :
    ∃ (v : Fin (n + 1) → P.F.A →+* ℂ) (δ : Circle → Fin (n + 3) → P.F.A →+* ℂ),
      (∀ j f, v j f = eval σ (p.tint R (pair x 1)) (γ j.castSucc.succ f)) ∧
      (∀ j, (v j).comp (Jet.origin S.C P.F) = a) ∧ (∀ θ, fixedMiddle v (δ θ)) ∧
      (∀ θ, fibreLit P a (a S.c)
        ((Real.exp (-R false) : ℂ) / ((rootHalo p.e).turn θ : ℂ)) (δ θ 0)) ∧
      ∀ θ, evalM σ (p.tint R (pair x θ)) (gate HahnSeries.C ρ D m shear γ).val =
        (gate σ ρ D m shear (δ θ)).val := by
  let z θ := fuse (horizontal R x) (vertical p.e R θ)
  have hz (θ : Circle) : p.tint R (pair x θ) = z θ := tint_eq_fuse p R x θ
  have hc : ∀ θ i f, Absolute σ (z θ) (γ i f) := by
    intro θ
    rw [← hz]
    exact converges θ
  let δ θ := evalMarkings σ (z θ) (hc θ)
  refine ⟨fun j => δ 1 j.castSucc.succ, δ, ?_, (h.realize ha (hc 1) (hc 1)).1,
    fun θ => (h.realize ha (hc 1) (hc θ)).2.1, ?_, ?_⟩
  · intro j f
    rw [hz]
    rfl
  · intro θ
    rw [← vertical_pow]
    exact (h.realize ha (hc 1) (hc θ)).2.2
  · intro θ
    rw [hz]
    exact evalM_gate σ (z θ) ρ D m shear (hc θ)

end
end SectionConjecture.LogBound.MovingGates.Vertical
