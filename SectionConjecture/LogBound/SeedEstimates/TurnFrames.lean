import SectionConjecture.LogBound.SeedEstimates.IssuedMoves
import SectionConjecture.LogBound.SeedEstimates.SplitTurns

/-!
# One integral frame at each ordinary vertex

Trwindow 92–116 and trmark 8–16, 189–196. First fix the input
frames, independently of the return. A single choice on an edge
includes both the new basis and the split matrix. An occurrence
passes its own integral turns to its parent, including when the
orientation changes between edges. The landing uses the very same
turns, normalized on the right by the inverse at zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open scoped LaurentSeries

local notation "iq" => Int.castRingHom ℚ
local notation "up₂" => algebraMap ℤ_[2] ℚ_[2]
local notation "rat₂" => algebraMap ℚ ℚ_[2]

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ} {i j : FI}

namespace Motion

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

structure Split (B : Matrix J I ℚ) (g : GL I ℚ) (h : GL J ℚ) where
  C : Matrix J I ℤ
  D : Matrix I J ℤ
  changed : h.val * B * g⁻¹.val = C.map iq

/-- The two matrices travel with the choice of basis. -/
def quotientBasis (B : Matrix J I ℚ) (epi : Function.Surjective B.mulVec) (g : GL I ℚ) :
    Σ h : GL J ℚ, {e : Split B g h // e.C * e.D = 1} :=
  Classical.choice (by
    obtain ⟨h, C, D, changed, split, _⟩ := image_frame B epi g
    exact ⟨⟨h, ⟨⟨C, D, changed⟩, split⟩⟩⟩)

def subobjectBasis (B : Matrix J I ℚ) (mono : Function.Injective B.mulVec) (h : GL J ℚ) :
    Σ g : GL I ℚ, {e : Split B g h // e.D * e.C = 1} :=
  Classical.choice (by
    obtain ⟨g, C, D, changed, split, _⟩ := intersection_frame B mono h
    exact ⟨⟨g, ⟨⟨C, D, changed⟩, split⟩⟩⟩)

abbrev frame (g : GL I ℚ) := GeneralLinearGroup.map rat₂ g
abbrev liftTurn (x : GL I ℤ_[2]) := GeneralLinearGroup.map up₂ x

/-- All turns in one basis. The integral landing turn is fixed by the
issued actions, including the turn-zero action of the same return. -/
def Shows (U : P → PointComparison I) (g : GL I ℚ) (l q : P) (x : ℤ → GL I ℤ_[2]) : Prop :=
  ∀ n, liftTurn (x n) = read (frame g) ((U q).move n) ∧
    liftTurn (x n * (x 0)⁻¹) = read (frame g) ((U l).move n)

theorem shows_of_turns {U : P → PointComparison I} {g : GL I ℚ} {l q : P}
    {x : ℤ → GL I ℤ_[2]} (u : Aligned U l q)
    (h : ∀ n, liftTurn (x n) = read (frame g) ((U q).move n)) : Shows U g l q x := by
  intro n
  refine ⟨h n, ?_⟩
  rw [u n, ratio, liftTurn, _root_.map_mul, map_inv,
    show GeneralLinearGroup.map up₂ (x n) = _ from h n,
    show GeneralLinearGroup.map up₂ (x 0) = _ from h 0]
  unfold read
  group

theorem Split.turn {U : P → PointComparison i} {V : P → PointComparison j}
    {a : Arrow R i j} {g : GL i.α ℚ} {h : GL j.α ℚ} (s : Split a.betti g h)
    (e : a.agrees φ U V) (q : P) (n : ℤ) :
    s.C.map (Int.castRingHom ℚ_[2]) * (read (frame g) ((U q).move n)).val =
      (read (frame h) ((V q).move n)).val * s.C.map (Int.castRingHom ℚ_[2]) := by
  have hc : (frame h).val * a.betti.map rat₂ * (frame g)⁻¹.val = s.C.map (Int.castRingHom ℚ_[2]) := by
    rw [frame, frame, ← map_inv]
    change h.val.map rat₂ * a.betti.map rat₂ * g⁻¹.val.map rat₂ = _
    rw [← Matrix.map_mul, ← Matrix.map_mul, s.changed]
    ext r t
    exact map_intCast rat₂ _
  rw [← hc]
  exact read_square (turn_square e q n) _ _

def Paired (C : Matrix J I ℤ) (x : ℤ → GL I ℤ_[2]) (y : ℤ → GL J ℤ_[2]) : Prop :=
  ∀ n, SquareAt C (x n) (y n) ∧ SquareAt C (x n * (x 0)⁻¹) (y n * (y 0)⁻¹)

theorem Split.paired {U : P → PointComparison i} {V : P → PointComparison j}
    {a : Arrow R i j} {g : GL i.α ℚ} {h : GL j.α ℚ} (s : Split a.betti g h)
    (e : a.agrees φ U V) {l q : P} {x : ℤ → GL i.α ℤ_[2]} {y : ℤ → GL j.α ℤ_[2]}
    (u : Shows U g l q x) (v : Shows V h l q y) : Paired s.C x y :=
  fun n => ⟨squareAt_of_map (s.turn e q n) (u n).1 (v n).1,
    squareAt_of_map (s.turn e l n) (u n).2 (v n).2⟩

theorem sum_turn (g : GL I ℚ) (h : GL J ℚ) (A : PointComparison I) (B : PointComparison J)
    (n : ℤ) {x : GL I ℤ_[2]} {y : GL J ℤ_[2]}
    (u : liftTurn x = read (frame g) (A.move n)) (v : liftTurn y = read (frame h) (B.move n)) :
    liftTurn (glSum (x,y)) = read (frame (glSum (g,h))) ((A.sum B).move n) := by
  unfold liftTurn frame at *
  rw [map_glSum, map_glSum, u, v, PointComparison.move_sum]
  simp only [read, ← map_inv, ← _root_.map_mul]
  rfl

end Motion

open Motion
variable [Tangent.Current] {X : P → PointComparison i}
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}
    (base : ∀ s : Input R P, GL s.n.α ℚ)

/-- Fixed on the ordinary expression, before any exponent or marking. -/
def Plan.basis (a : Plan φ i X F) : GL i.α ℚ := by
  induction a with
  | fuel s => exact base s
  | plus _ _ g h => exact glSum (g,h)
  | map _ f _ epi g => exact (quotientBasis f.betti epi g).1
  | comap _ f _ mono h => exact (subobjectBasis f.betti mono h).1


/-- Trace the chosen integral actions down the original expression.
The action returned to a parent is literally the action checked at the
child. The arrows use the same split matrix at every depth and turn. -/
def Plan.IntegralTurns (a : Plan φ i X F) (l q : P) : (ℤ → GL i.α ℤ_[2]) → Prop := by
  induction a with
  | fuel s => exact Shows s.shot (base s) l q
  | @plus _ _ U V _ _ a b left right =>
    exact fun z => Shows (fun p => (U p).sum (V p)) (glSum (a.basis base, b.basis base)) l q z ∧
      ∃ x y, left x ∧ right y ∧ ∀ n, z n = glSum (x n, y n)
  | @map _ _ _ V _ a f _ epi child =>
    let choice := quotientBasis f.betti epi (a.basis base)
    exact fun y => Shows V choice.1 l q y ∧ ∃ x, child x ∧ Paired choice.2.val.C x y
  | @comap _ _ U _ _ b f _ mono child =>
    let choice := subobjectBasis f.betti mono (b.basis base)
    exact fun x => Shows U choice.1 l q x ∧ ∃ y, child y ∧ Paired choice.2.val.C x y

theorem Plan.IntegralTurns.shows {a : Plan φ i X F} {l q : P} {x : ℤ → GL i.α ℤ_[2]}
    (h : a.IntegralTurns base l q x) : Shows X (a.basis base) l q x := by
  cases a with
  | fuel => exact h
  | plus | map | comap => exact h.1

/-- The basis at a vertex depends on the plan and the input table.
The return supplies turns there without any new choice of lattice. -/
theorem Plan.integral_turns (a : Plan φ i X F) (l q : P)
    (land : ∀ s ∈ a.inputs, Aligned s.shot l q)
    (issued : ∀ s ∈ a.inputs, ∀ n, ∃ x, liftTurn x = read (frame (base s)) ((s.shot q).move n)) :
    ∃ x, a.IntegralTurns base l q x := by
  induction a with
  | fuel s =>
    choose x hx using issued s (List.mem_singleton_self _)
    exact ⟨x, shows_of_turns (land s (List.mem_singleton_self _)) hx⟩
  | plus a b left right =>
    have la : ∀ s ∈ a.inputs, Aligned s.shot l q := fun s hs => land s (List.mem_append_left _ hs)
    have lb : ∀ s ∈ b.inputs, Aligned s.shot l q := fun s hs => land s (List.mem_append_right _ hs)
    obtain ⟨x, hx⟩ := left la (fun s hs => issued s (List.mem_append_left _ hs))
    obtain ⟨y, hy⟩ := right lb (fun s hs => issued s (List.mem_append_right _ hs))
    have u := (a.aligned_issued l q la).1
    have v := (b.aligned_issued l q lb).1
    refine ⟨fun n => glSum (x n, y n), shows_of_turns (u.plus v) ?_, x, y, hx, hy, fun _ => rfl⟩
    intro n
    exact sum_turn _ _ _ _ n (hx.shows base n).1 (hy.shows base n).1
  | map a f agree epi child =>
    obtain ⟨x, hx⟩ := child land issued
    let e := quotientBasis f.betti epi (a.basis base)
    have u := hx.shows base
    have v := (a.aligned_issued l q land).1.image agree epi
    choose y hy using fun n => quotient_turn e.2.property (e.2.val.turn agree q n) (u n).1
    have shown := shows_of_turns (g := e.1) (x := y) v (fun n => (hy n).1)
    exact ⟨y, shown, x, hx, e.2.val.paired agree u shown⟩
  | comap b f agree mono child =>
    obtain ⟨y, hy⟩ := child land issued
    let e := subobjectBasis f.betti mono (b.basis base)
    have v := hy.shows base
    have u := (b.aligned_issued l q land).1.preimage agree mono
    choose x hx using fun n => subobject_turn e.2.property (e.2.val.turn agree q n) (v n).1
    have shown := shows_of_turns (g := e.1) (x := x) u (fun n => (hx n).1)
    exact ⟨x, shown, y, hy, e.2.val.paired agree shown v⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
