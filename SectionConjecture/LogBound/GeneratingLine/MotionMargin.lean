import SectionConjecture.LogBound.MarkedCharts.ChartMargin
import SectionConjecture.LogBound.MarkedCharts.ChartReturn

/-!
# Strict margin on the common spread before projecting to any detector

Trmark 93–160. Use one sheet over the measured lift. Descent to the
rational chart identifies the whole ring map after fixing its ground
embedding. Only after that identification do we restrict to the
different ordered detector charts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open Metric OAI.NumberTheory.Transcendence MarkedCharts

/-- The rational chart and the ground embedding together determine
the point. We only need uniqueness on the constant family. -/
private theorem equal_over_chart {k T : Type} [Field k] [CharZero k] [CommRing T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* T} (A : RationalChart f)
    {p q : T →+* ℂ} (hc : p.comp A.incl = q.comp A.incl)
    (hk : ∀ a, p (f (MvPolynomial.C a)) = q (f (MvPolynomial.C a))) : p = q := by
  obtain ⟨x, hx, _, _, _, uniq⟩ := A.extend_family (fun _ : Unit => q.comp A.incl)
    (fun _ => continuous_const) () q rfl
  exact (uniq () p hc hk).trans hx

/-- A single tag identifies the given point through the full spread.
The conclusion on the full spread applies to readings over the specified
ground embedding, including the initial reading before passive travel. -/
theorem motion_margin {k S E T J : Type} [Field k] [CharZero k]
    [CommRing S] [CommRing E] [CommRing T] [Algebra S E]
    [Module.Finite S E] [Algebra.Etale S E] [Finite J]
    (z : S →+* ℂ) (r₀ : J → E →+* ℂ)
    (full : ∀ m : E →+* ℂ, (∀ a, m (algebraMap S E a) = z a) → ∃ j, m = r₀ j)
    {g : ℕ} {f : MvPolynomial (Fin g) k →+* T} (A : RationalChart f)
    (i : T →+* E) (σ : k →+* ℂ)
    (b : J → (Fin g → ℂ) → T →+* ℂ) (r : J → ℝ) (pos : ∀ j, 0 < r j)
    (start : ∀ j, b j 0 = (r₀ j).comp i)
    (ground : ∀ j x a, b j x (f (MvPolynomial.C a)) = σ a)
    (coord : ∀ j, ∀ x ∈ closedBall 0 (r j), ∀ a,
      b j x (f (MvPolynomial.X a)) = b j 0 (f (MvPolynomial.X a)) + x a)
    (cont : ∀ j a, ContinuousOn (fun x => b j x a) (closedBall 0 (r j)))
    {η : ℝ} (hη : 0 < η) :
    ∃ V : Set (Sol (algebraMap ℤ ℂ) S), ⟨z, fun _ => by simp⟩ ∈ V ∧ IsOpen V ∧
      ∀ m : E →+* ℂ, ⟨m.comp (algebraMap S E), fun _ => by simp⟩ ∈ V →
        (∀ c, m (i (f (MvPolynomial.C c))) = σ c) →
        ∃ j, ∃ x ∈ closedBall (0 : Fin g → ℂ) (r j), ‖x‖ < η / 2 ∧ b j x = m.comp i := by
  let o : Sol (algebraMap ℤ ℂ) S := ⟨z, fun _ => by simp⟩
  let ref : J → Sol (algebraMap ℤ ℂ) E := fun j => ⟨r₀ j, fun _ => by simp⟩
  have hall (m : Sol (algebraMap ℤ ℂ) E) (hm : m.restrict S = o) : ∃ j, m = ref j := by
    obtain ⟨j, hj⟩ := full m.toRingHom (fun a => DFunLike.congr_fun hm a)
    exact ⟨j, Sol.ext (RingHom.congr_fun hj)⟩
  let χ : J → (Fin g → ℂ) → A.R →+* ℂ := fun j x => (b j x).comp A.incl
  have anchor (j) : χ j 0 = (ref j).toRingHom.comp (i.comp A.incl) :=
    congrArg (fun h : T →+* ℂ => h.comp A.incl) (start j)
  obtain ⟨V, ho, hv, pick⟩ := chart_margin o ref hall A.chart A.etale (i.comp A.incl)
    χ r pos anchor (fun j a => cont j (A.incl a)) (fun j x hx a => by
      simp only [χ, RingHom.comp_apply, A.coord, coord j x hx, start]
      rfl) hη
  refine ⟨V, ho, hv, fun m hm hk => ?_⟩
  let y : Sol (algebraMap ℤ ℂ) E := ⟨m, fun _ => by simp⟩
  obtain ⟨s, j, through, _, near⟩ := pick y hm
  have h := (near ⟨y.restrict S, hm⟩).2
  rw [through] at h
  obtain ⟨x, hx, small, eq⟩ := h
  exact ⟨j, x, hx, small, equal_over_chart A eq
    (fun a => (ground j x a).trans (hk a).symm)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
