import SectionConjecture.LogBound.SeedEstimates.GeometricTree

/-!
# One change at both uses of an intermediate vertex

For #2721, #3672, trwindow 92–116. This is the rational dyadic
calculation, before choosing stable integral lattices or reducing.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport
open scoped LaurentSeries

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ} {i j : FI}

namespace Motion

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Each basis change is directed from the given coordinates to the issued ones. -/
def read (g : GL I ℚ_[2]) (A : GL I ℚ_[2]) := g * A * g⁻¹

def ratio (X : P → PointComparison I) (q : P) (n : ℤ) :=
  (X q).move n * ((X q).move 0)⁻¹

def Same (X : P → PointComparison I) (l q : P) (g : GL I ℚ_[2]) : Prop :=
  ∀ n, read g ((X l).move n) = read g (ratio X q n)

/-- The very same expression for the edge acts on the two turns. -/
def Square (X : P → PointComparison i) (Y : P → PointComparison j)
    (a : Arrow R i j) (l q : P) (g : GL i.α ℚ_[2]) (h : GL j.α ℚ_[2]) : Prop :=
  let f := h.val * a.betti.map (algebraMap ℚ ℚ_[2]) * g⁻¹.val
  ∀ n, f * (read g ((X q).move n)).val = (read h ((Y q).move n)).val * f ∧
    f * (read g (ratio X q n)).val = (read h ((Y l).move n)).val * f

/-- Equality in the initial coordinates, before any change to a common frame. -/
def Aligned (X : P → PointComparison I) (l q : P) : Prop :=
  ∀ n, (X l).move n = ratio X q n

theorem Aligned.same {X : P → PointComparison I} {l q : P} (e : Aligned X l q)
    (g : GL I ℚ_[2]) : Same X l q g := fun n => congrArg (read g) (e n)

theorem read_square {J : Type} [Fintype J] [DecidableEq J] {A : GL I ℚ_[2]} {B : GL J ℚ_[2]}
    {f : Matrix J I ℚ_[2]} (e : f * A.val = B.val * f) (g : GL I ℚ_[2]) (h : GL J ℚ_[2]) :
    h.val * f * g⁻¹.val * (read g A).val = (read h B).val * (h.val * f * g⁻¹.val) := by
  simp only [read, Units.val_mul, Matrix.mul_assoc, gl_inv_mul_cancel_left]
  rw [← Matrix.mul_assoc f A.val, e, Matrix.mul_assoc]

section
variable {U : P → PointComparison i} {V : P → PointComparison j}
    {a : Arrow R i j} {l q : P}

theorem turn_square (e : a.agrees φ U V) (q : P) (n : ℤ) :
    a.betti.map (algebraMap ℚ ℚ_[2]) * ((U q).move n).val =
      ((V q).move n).val * a.betti.map (algebraMap ℚ ℚ_[2]) :=
  PointComparison.move_sq _ _ (e q).N (e q).tr.symm n

theorem ratio_square (e : a.agrees φ U V) (q : P) (n : ℤ) :
    a.betti.map (algebraMap ℚ ℚ_[2]) * (ratio U q n).val =
      (ratio V q n).val * a.betti.map (algebraMap ℚ ℚ_[2]) := by
  rw [ratio, ratio, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc,
    turn_square e, Matrix.mul_assoc, msq_inv (turn_square e q 0), Matrix.mul_assoc]

theorem Aligned.square (e : a.agrees φ U V) (v : Aligned V l q)
    (g : GL i.α ℚ_[2]) (h : GL j.α ℚ_[2]) : Square U V a l q g h := by
  intro n
  refine ⟨read_square (turn_square e q n) g h, ?_⟩
  rw [v n]
  exact read_square (ratio_square e q n) g h

theorem Aligned.image (u : Aligned U l q) (e : a.agrees φ U V)
    (epi : Function.Surjective a.betti.mulVec) : Aligned V l q := by
  obtain ⟨C, hc⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp epi
  have r : a.betti.map (algebraMap ℚ ℚ_[2]) * C.map (algebraMap ℚ ℚ_[2]) = 1 := by
    rw [← Matrix.map_mul, hc, Matrix.map_one] <;> simp
  intro n
  apply Units.ext
  have eq := turn_square e l n
  rw [u n, ratio_square e] at eq
  have t := congrArg (fun A => A * C.map (algebraMap ℚ ℚ_[2])) eq.symm
  simpa only [Matrix.mul_assoc, r, Matrix.mul_one] using t

theorem Aligned.preimage (v : Aligned V l q) (e : a.agrees φ U V)
    (mono : Function.Injective a.betti.mulVec) : Aligned U l q := by
  obtain ⟨L, hL⟩ := a.betti.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr mono)
  have hc : LinearMap.toMatrix' L * a.betti = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro x
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]
    exact LinearMap.congr_fun hL _
  have r : (LinearMap.toMatrix' L).map (algebraMap ℚ ℚ_[2]) *
      a.betti.map (algebraMap ℚ ℚ_[2]) = 1 := by
    rw [← Matrix.map_mul, hc, Matrix.map_one] <;> simp
  intro n
  apply Units.ext
  have eq := turn_square e l n
  rw [v n, ← ratio_square e] at eq
  have t := congrArg (fun A => (LinearMap.toMatrix' L).map (algebraMap ℚ ℚ_[2]) * A) eq
  simpa only [← Matrix.mul_assoc, r, Matrix.one_mul] using t

theorem Aligned.plus (u : Aligned U l q) (v : Aligned V l q) :
    Aligned (fun p => (U p).sum (V p)) l q := by
  intro n
  simp only [PointComparison.move_sum, u n, v n, ratio, ← map_inv, ← _root_.map_mul]
  rfl

theorem read_plus (u : GL i.α ℚ_[2]) (v : GL j.α ℚ_[2]) (g : GL (i.α ⊕ j.α) ℚ_[2])
    (A : GL i.α ℚ_[2]) (B : GL j.α ℚ_[2]) :
    read (g * (glSum (u,v))⁻¹) (glSum (read u A, read v B)) = read g (glSum (A,B)) := by
  have e : glSum (read u A, read v B) = read (glSum (u,v)) (glSum (A,B)) := by
    simp only [read, ← map_inv, ← _root_.map_mul]
    rfl
  rw [e]
  unfold read
  group

end
end Motion

open Motion

variable [Tangent.Current] {X : P → PointComparison i}
  {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}

/-- Descend one edge with a fixed basis at the child, using that very
basis for its entire subtree. For an ordered sum retain the actual
block coordinates of the two children. -/
def Plan.IssuedMoves (a : Plan φ i X F) (l q : P) : GL i.α ℚ_[2] → Prop := by
  induction a with
  | fuel s => exact fun g => Same s.shot l q g
  | @plus i j U V _ _ _ _ left right =>
    exact fun g => Same (fun p => (U p).sum (V p)) l q g ∧
      ∀ (u : GL i.α ℚ_[2]) (v : GL j.α ℚ_[2]), left u ∧ right v ∧
        ∀ n, read (g * (glSum (u,v))⁻¹)
          (glSum (read u (ratio U q n), read v (ratio V q n))) =
          read g (((U l).sum (V l)).move n)
  | @map _ _ U V _ _ f _ _ child =>
    exact fun h => Same V l q h ∧ ∀ g, child g ∧ Square U V f l q g h
  | @comap _ _ U V _ _ f _ _ child =>
    exact fun g => Same U l q g ∧ ∀ h, child h ∧ Square U V f l q g h

theorem Plan.aligned_issued (a : Plan φ i X F) (l q : P)
    (h : ∀ s ∈ a.inputs, Aligned s.shot l q) :
    Aligned X l q ∧ ∀ g, a.IssuedMoves l q g := by
  induction a with
  | fuel s =>
    have e := h s (by exact List.mem_singleton_self _)
    exact ⟨e, e.same⟩
  | plus a b left right =>
    obtain ⟨u, hu⟩ := left (fun s hs => h s (List.mem_append_left _ hs))
    obtain ⟨v, hv⟩ := right (fun s hs => h s (List.mem_append_right _ hs))
    have e := u.plus v
    refine ⟨e, fun g => ⟨e.same g, fun i j => ⟨hu i, hv j, ?_⟩⟩⟩
    intro n
    rw [PointComparison.move_sum, u n, v n, read_plus]
  | map _ _ agree epi child =>
    obtain ⟨u, hu⟩ := child h
    have v := u.image agree epi
    exact ⟨v, fun g => ⟨v.same g, fun k => ⟨hu k, v.square agree k g⟩⟩⟩
  | comap _ _ agree mono child =>
    obtain ⟨v, hv⟩ := child h
    have u := v.preimage agree mono
    exact ⟨u, fun g => ⟨u.same g, fun k => ⟨hv k, v.square agree g k⟩⟩⟩

theorem Plan.issuedMoves_of_inputs (a : Plan φ i X F) (l q : P)
    (h : ∀ s ∈ a.inputs, ∀ n, (s.shot l).move n = ratio s.shot q n) :
    ∀ g, a.IssuedMoves l q g := by
  exact (a.aligned_issued l q h).2

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
