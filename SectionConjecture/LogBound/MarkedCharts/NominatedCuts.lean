import SectionConjecture.LogBound.JointPlan.Centres.NominatedRepath
import SectionConjecture.LogBound.MarkedCharts.NamedFibre

/-!
# Nominated roots in the actual marked tuples

Start with the comparison for the transported and the local division
markings. At each end use the chosen long root with its own cycle basis.
The integral shifts are reduced after cutting to the band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.Sources

open AlgebraicGeometry OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open PadicSchanuel MarkedWires NominatedFrames TorusCharts.LevelMarkings
open JointPlan.Centres JointPlan.Centres.Restriction

variable {U J : Type} [CommRing U] [ConnectedSpace (PrimeSpectrum U)]
    {A : J → Type} [∀ j, CommRing (A j)] [∀ j, Algebra U (A j)]
    {x y : U →+* ℂ} {l : ℕ} {K : Region} {Z : Systems}
    {S : Polylogarithm.Shape} {u : S.Q → ℂˣ}
    {G : Type} [AddCommGroup G] {Y : G} {h d R : ℕ}

theorem chart_shift (s : Sources A x y Z S u l) (hl : K.len ≤ l) (f : Frames A y)
    (p q : PathCoordinates.Mark h (2 ^ l) Y) (z : Fin h → ℤ)
    (root : p.point (Marking.reduce (2 ^ l) z) = q.root) :
    let a := s.chart hl f (fun _ => p)
    let b := s.chart hl f (fun _ => q)
    (a.path.frame b.path 1 S.D).c = Marking.reduce (2 ^ K.len) z := by
  have shift : p.shift q = Marking.reduce (2 ^ l) z := by
    apply p.injective
    rw [root]
    exact sub_eq_iff_eq_add.mpr (p.shift_eq q).symm
  let e : 2 ^ l = 2 ^ (l - K.len) * 2 ^ K.len := by rw [← pow_add, Nat.sub_add_cancel hl]
  exact PathLifts.shift p q e (by positivity) (by positivity) shift

variable {W I X O : FI} {v : Restriction W h d R}

set_option maxHeartbeats 400000 in
/-- The input equality is the last conclusion of `on_tilt_route`.
The second point equation is supplied by `panelMark_fixed_flags`
at the local end. The first one uses the transported source root. -/
theorem nominated_roots (s : Sources A x y (systems W h d R I X O) S u l)
    (hl : K.len ≤ l) (f g : Frames A y) (b t : v.Basis)
    {T : Type} (E : Coeff h d R ≃ T × S.Pin)
    (r a : PathCoordinates.Mark h (2 ^ l) Y)
    (read :
      let left := s.chart hl f (fun _ => r)
      let right := s.chart hl g (fun _ => a)
      t.ingress K I X O (right.path.frame right.path 1 0) =
        view E (b.ingress K I X O (left.path.frame left.path 1 0)) left right)
    (p q : PathCoordinates.Mark h (2 ^ l) Y) (z w : Fin h → ℤ)
    (hp : r.point (Marking.reduce (2 ^ l) z) = p.root)
    (hq : a.point (Marking.reduce (2 ^ l) w) = q.root) :
    let left := s.chart hl f (fun _ => p)
    let right := s.chart hl g (fun _ => q)
    let F := (s.chart hl f (fun _ => r)).path.frame left.path 1 S.D
    let B := (s.chart hl g (fun _ => a)).path.frame right.path 1 S.D
    F.c = Marking.reduce (2 ^ K.len) z ∧ B.c = Marking.reduce (2 ^ K.len) w ∧
      t.ingress K I X O B = view E (b.ingress K I X O F) left right := by
  intro left right F B
  refine ⟨s.chart_shift hl f r p z hp, s.chart_shift hl g a q w hq, ?_⟩
  exact b.nominated_repath K t I X O E (s.chart hl f (fun _ => r))
    (s.chart hl g (fun _ => a)) read left.path right.path

end SectionConjecture.LogBound.MarkedCharts.Sources
