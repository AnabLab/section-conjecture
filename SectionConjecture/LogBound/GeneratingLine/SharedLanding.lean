import SectionConjecture.LogBound.GeneratingLine.MotionMargin
import SectionConjecture.LogBound.GeneratingLine.CompactMotion
import SectionConjecture.LogBound.TorusCharts.ReferenceFibre

/-!
# A common landing before reading the ordered detectors

Trmark 93–220 and trwindow 92–116. One desk mark is continued over
each original lift of the final spread. Use that motion at the actual
measured point on the joint cover, before restricting it to any line.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open SAV AV Vertical OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Metric TorusCharts MarkedCharts

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    {G : AbVar k} {g N : ℕ} {V : Universal G g} {U : ScalarOpen V.family}
    {K L : Type} [Field K] [Field L]
    [Algebra (MvPolynomial (Fin g) U.C.R) K] [Algebra K L]
    (B : Centre U N K L) (σ : k →+* ℂ) (H : Hall) (i : H.A →+* B.ring)
    (y₀ : B.Fibre → H.Mark) (a : H.A)


/-- All detectors use the same final spread and the same mark above
each displacement. The compact set is independent of later orders. -/
structure SharedLanding where
  W : Set H.Mark
  present : W.Nonempty
  compact : IsCompact W
  regular : ∀ y ∈ W, H.eval y a ≠ 0
  b : B.Fibre → (Fin (g + (model G).dim) → ℂ) → B.ring →+* ℂ
  r : B.Fibre → ℝ
  pos : ∀ j, 0 < r j
  y : ∀ j, C(↥(closedBall (0 : Fin (g + (model G).dim) → ℂ) (r j)), H.Mark)
  start : ∀ j, b j 0 = σ.comp j.toRingHom
  ground : ∀ j x c, b j x (B.spreadChart (MvPolynomial.C c)) = σ c
  coord : ∀ j, ∀ x ∈ closedBall (0 : Fin (g + (model G).dim) → ℂ) (r j), ∀ l,
    b j x (B.spreadChart (MvPolynomial.X l)) =
      σ.comp j.toRingHom (B.spreadChart (MvPolynomial.X l)) + x l
  cont : ∀ j v, ContinuousOn (fun x => b j x v) (closedBall 0 (r j))
  first : ∀ j h, y j ⟨0, h⟩ = y₀ j
  reads : ∀ j t, H.eval (y j t) = (b j t.val).comp i ∧ y j t ∈ W

omit [CharZero k] [IsAlgClosed k] in
/-- Fix the motions and compact landing set for the full fibre. -/
theorem shared_landing (present : Nonempty B.Fibre)
    (start : ∀ j, H.eval (y₀ j) = (σ.comp j.toRingHom).comp i)
    (hr : ∀ j, H.eval (y₀ j) a ≠ 0) : Nonempty (SharedLanding B σ H i y₀ a) := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨W, ne, compact, regular, moves⟩ := compact_motion B.spreadChart B.spreadChart_etale
    (fun j : B.Fibre => σ.comp j.toRingHom) σ (fun j => TraceCharts.fibre_point_spreadChart j)
    H i y₀ start a hr
  choose b r pos y init ground coord cont first reads using moves
  exact ⟨⟨W, ne, compact, regular, b, r, pos, y, init, ground, coord, cont, first, reads⟩⟩

variable {B σ H i y₀ a} (w : SharedLanding B σ H i y₀ a)
    {O : OriginChart G} {s : V.family.Normalized O} (P : B.chart.Pullback s)

local notation "S₁" => Localization.Away P.d
local notation "E₁" => P.Cover B.ring

/-- Take one joint row over the selected translated argument. Its
restriction to the spread fixes a common reference and displacement
before the detectors, even when their rational charts differ. -/
theorem SharedLanding.initial (A : RationalChart B.spreadChart)
    {η : ℝ} (hη : 0 < η) :
    letI : Algebra ℤ (S₁) := Ring.toIntAlgebra _
    let o : Sol (algebraMap ℤ ℂ) (S₁) := ⟨σ.comp P.zeroPoint, fun _ => by simp⟩
    ∃ V : Set (Sol (algebraMap ℤ ℂ) (S₁)), o ∈ V ∧ IsOpen V ∧
      ∀ m : (E₁) →+* ℂ, ⟨m.comp (algebraMap (S₁) (E₁)), fun _ => by simp⟩ ∈ V →
        (∀ c, m (P.fromSpread B.ring (B.spreadChart (MvPolynomial.C c))) = σ c) →
        ∃ j : B.Fibre, ∃ x ∈ closedBall (0 : Fin (g + (model G).dim) → ℂ) (w.r j), ‖x‖ < η / 2 ∧
          w.b j x = m.comp (P.fromSpread B.ring) := by
  let : Finite B.Fibre := CentreFibre.finite B.chart.centre B.ring
  obtain ⟨_, fin, et, _⟩ := B.cover_properties P
  obtain ⟨e, he⟩ := B.reference_fibre P σ
  -- Keep the evaluation while changing the presentation of the integer
  -- algebra on the localization and the tensor product.
  have raw (m : (E₁) →+* ℂ) (hm : ∀ a : (S₁), m (algebraMap (S₁) (E₁) a) =
      σ (P.zeroPoint a)) : ∃ j, m = (e j).val.toRingHom := by
    obtain ⟨j, hj⟩ := e.surjective ⟨⟨m, fun _ => by simp⟩, Sol.ext hm⟩
    exact ⟨j, congrArg (fun z => z.val.toRingHom) hj.symm⟩
  exact motion_margin (S := S₁) (J := B.Fibre) (σ.comp P.zeroPoint)
    (fun j => (e j).val.toRingHom) raw A (P.fromSpread B.ring) σ w.b w.r w.pos
    (fun j => (w.start j).trans (he j).symm) w.ground
    (fun j x hx l => by rw [w.start]; exact w.coord j x hx l) w.cont hη

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine
