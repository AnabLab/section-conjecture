import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import SectionConjecture.LogBound.PointRoots.Field
import SectionConjecture.LogBound.MarkedCharts.ChartEnd

/-!
# Fixed nominations throughout both lists

Trmark 374–404. Choose a long generator once, and all the tuples over
the original lifts before any receiver embedding or matching. Include
the discarded lifts. An arbitrary pair can subsequently be read using
the two projected paths. The short point constants of all the lifts
also fit in one extension of the field of the moving gates.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings EtalePathAction
open VolumeComparison Puiseux Arith PadicSchanuel Radicals ArcGates
open TorusActions

variable {R N I K : Type} [CommRing R] [Field K]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b l : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)
    {a : R →+* K} (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i)))
    (hl : l ≤ b + 1)

/-- The choices made at one address before a matching. Its long
generator is shared with the entire list. -/
structure Extension (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i)))
    (hl : l ≤ b + 1) (ζ : Kˣ) where
  r : I → Kˣ
  powers : ∀ i, r i ^ (2 ^ (b + 1) : ℕ) = Units.map a.toMonoidHom (u i)
  lifts : ∀ i, r i ^ (2 ^ (b + 1 - l) : ℕ) = s.r i
  half : ζ ^ (2 ^ b : ℕ) = -1
  generator : ζ ^ (2 ^ (b + 1 - l) : ℕ) = s.ζ

variable {B : Type} (a₀ : B → R →+* K)
    (S : ∀ j, Endpoint (2 ^ l) (fun i => Units.map (a₀ j).toMonoidHom (u i)))

/-- The index can be the disjoint union of the full common and arc
lists. Its short markings may already be prescribed. -/
theorem extend_all [IsAlgClosed K] {z : Kˣ} (hz : IsPrimitiveRoot z (2 ^ l))
    (same : ∀ j, (S j).ζ = z) (hl : l ≤ b + 1) :
    ∃ ζ : Kˣ, Nonempty (∀ j, Extension u (S j) hl ζ) := by
  obtain ⟨ζ, hζ, he⟩ := extend_generator hz hl
  choose r hr hr' using fun j => extend_points (S j) hl
  exact ⟨ζ, ⟨fun j => ⟨r j, hr j, hr' j, hζ, he.trans (same j).symm⟩⟩⟩

namespace Extension

variable {u s hl} {ζ : Kˣ} (m : Extension u s hl ζ) (g : ∀ n, Sol a (F n).A)

include m in
private theorem gen_half : ζ ^ (2 ^ b : ℕ) = Units.map a.toMonoidHom (-1 : Rˣ) := by
  rw [m.half]
  apply Units.ext
  change -1 = a (-1)
  simp

def tuple : Frames (family F u) a :=
  nominate F u g ζ m.gen_half m.r m.powers

theorem tuple_system (n : N) : m.tuple F g (.inl n) = g n := rfl

variable [CharZero K] [ConnectedSpace (PrimeSpectrum R)] {J : Type} [Fintype J]
    {v : Option Nat.Primes} {σ : K →+* completedAt v}

/-- Each projected tuple has the prescribed generator and the
continued roots, for any later choice of chart at this lift. -/
theorem read (h₂ : IsUnit (2 : R)) (τ : completedAt v →+* ℂ)
    {ν : AbsoluteValue ℂ ℝ} (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (odd : ν 2 = 1)
    (hw : wild v (2 ^ (b + 1)) = 0) (hw' : wild v (2 ^ l) = 0)
    (E : ChartEnd u a σ J) (q : E.Above τ) :
    letI := etale F u h₂
    let f : Frames (family F u) (E.point τ) :=
      fun j => sol (E.project τ q) ((m.tuple F g j).map (τ.comp σ))
    let e := (roots F u (E.point τ)).atLevel hl f
    (e.ζ : ℂ) = τ (σ s.ζ) ∧ ∀ i, τ (σ (s.r i)) * E.short τ l i = (e.r i : ℂ) := by
  intro f e
  let d : I → ℂˣ := fun i => Units.mk0 _ (E.branch τ hw hν hv i).ne
  have hd (i : I) : Branch (2 ^ (b + 1)) ν (E.change τ i) (d i) := E.branch τ hw hν hv i
  obtain ⟨hδ, he⟩ := E.principal τ F h₂ hw hν hv q (m.tuple F g) d hd
  have eq : f = transport F u d (E.project τ q) hδ
      (fun j => (m.tuple F g j).map (τ.comp σ)) := funext he
  have H := nominated F u g ζ m.gen_half m.r m.powers (τ.comp σ) (E.project τ q) d hδ hl
  dsimp only [e]
  rw [eq]
  unfold tuple
  constructor
  · rw [H.1, ← map_pow, m.generator]
    rfl
  · intro i
    rw [H.2, mul_pow, ← map_pow, m.lifts, Units.val_mul, Units.val_pow_eq_pow_val,
      reduce_branch hv odd (hd i) (E.branch τ hw' hν hv i) hl]
    rfl

end Extension

section Ground

open Encoding EncodingParameters ShutterRoots

variable {k : Type} [Field k] [NumberField k] [Finite B] [Finite I]
    (φ : k →+* qbar) (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E]
    (x : B → R →+* qbar)
    (s₀ : ∀ j, Endpoint (2 ^ l) (fun i => Units.map (x j).toMonoidHom (u i)))

/-- Adjoin all the already chosen point roots and the shared generator
to the coefficient field of the moving gates. The same stationary
marking works at every lift. -/
theorem common_field {z : qbarˣ} (hz : IsPrimitiveRoot z (2 ^ l))
    (same : ∀ j, (s₀ j).ζ = z)
    {D : ℕ} (hD : 0 < D) (g : EncodingParameters) (β θ : k) :
    ∃ L : IntermediateField ℚ qbar, FiniteDimensional ℚ L ∧ E ≤ L ∧
      ∃ (ι : k →+* L) (U : ShutterRoots.Marking (2 ^ l) D g (ι β) (ι θ))
        (P : B → I → L), (algebraMap L qbar).comp ι = φ ∧
      (∀ j, algebraMap L qbar U.ζ = (s₀ j).ζ) ∧
      (∀ j i, algebraMap L qbar (P j i) = (s₀ j).r i) ∧
      (∀ j i, P j i ≠ 0) ∧ ∀ j i, algebraMap L qbar (P j i ^ (2 ^ l : ℕ)) = x j (u i) := by
  obtain ⟨K, hK, he, _, r, _, hr⟩ := ShutterRoots.cover φ E
    (fun a : B × I => ((s₀ a.1).r a.2 : qbar))
  obtain ⟨L, hL, hl, ι, U, hi, hU⟩ := ShutterRoots.exists_marking φ K
    (IsPrimitiveRoot.coe_units_iff.mpr hz) (by positivity) hD g β θ
  let P : B → I → L := fun j i => ⟨r (j, i), hl (r (j, i)).property⟩
  have hp (j : B) (i : I) : algebraMap L qbar (P j i) = (s₀ j).r i := hr (j, i)
  refine ⟨L, hL, he.trans hl, ι, U, P, hi, fun j =>
    hU.trans (congrArg Units.val (same j).symm), hp, ?_, ?_⟩
  · intro j i h
    apply ((s₀ j).r i).ne_zero
    rw [← hp, h, map_zero]
  · intro j i
    rw [map_pow, hp]
    exact congrArg Units.val ((s₀ j).power i)

end Ground

/-- A whole list of unreduced marked sections at one order. The
addresses are arbitrary, with no condition on eventual acceptance. -/
structure Nominations (x : B → R →+* K)
    (s₀ : ∀ j, Endpoint (2 ^ l) (fun i => Units.map (x j).toMonoidHom (u i)))
    (hl : l ≤ b + 1) where
  ζ : Kˣ
  lifts : ∀ j, Extension u (s₀ j) hl ζ
  sections : ∀ j n, Sol (x j) (F n).A

theorem nominations [Algebra ℚ R] [Countable R] [IsAlgClosed K]
    {z : Kˣ} (hz : IsPrimitiveRoot z (2 ^ l)) (same : ∀ j, (S j).ζ = z)
    (hl : l ≤ b + 1) : Nonempty (Nominations F u a₀ S hl) := by
  obtain ⟨ζ, ⟨m⟩⟩ := extend_all u a₀ S hz same hl
  exact ⟨⟨ζ, m, fun j n => ((F n).nonempty_sol (a₀ j)).some⟩⟩

namespace Nominations

variable {F u a₀ S hl} (P : Nominations F u a₀ S hl)

def frame (j : B) : Frames (family F u) (a₀ j) :=
  (P.lifts j).tuple F (P.sections j)

theorem system (j : B) (n : N) : P.frame j (.inl n) = P.sections j n := rfl

variable [ConnectedSpace (PrimeSpectrum R)] [CharZero K]
    {J J' : Type} [Fintype J] [Fintype J'] {v : Option Nat.Primes}
    {σ : K →+* completedAt v}

/-- Read any two lifts of the fixed list after receiving their match.
The system tuples and long generator are unchanged if the pairing
is altered at another embedding. -/
theorem pair (h₂ : IsUnit (2 : R)) (i j : B) (τ : completedAt v →+* ℂ)
    {ν : AbsoluteValue ℂ ℝ} (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (odd : ν 2 = 1)
    (hw : wild v (2 ^ (b + 1)) = 0) (hw' : wild v (2 ^ l) = 0)
    (E : ChartEnd u (a₀ i) σ J) (E' : ChartEnd u (a₀ j) σ J')
    (q : E.Above τ) (q' : E'.Above τ)
    (same : ∀ k, E'.point τ (u k) = E.point τ (u k)) :
    letI := etale F u h₂
    let f : Frames (family F u) (E.point τ) :=
      fun k => sol (E.project τ q) ((P.frame i k).map (τ.comp σ))
    let f' : Frames (family F u) (E'.point τ) :=
      fun k => sol (E'.project τ q') ((P.frame j k).map (τ.comp σ))
    let e := (roots F u (E.point τ)).atLevel hl f
    let e' := (overCommon F u same).atLevel hl f'
    (e.ζ : ℂ) = τ (σ (S i).ζ) ∧ (e'.ζ : ℂ) = τ (σ (S i).ζ) ∧
    (∀ k, τ (σ ((S i).r k)) * E.short τ l k = (e.r k : ℂ)) ∧
    (∀ k, τ (σ ((S j).r k)) * E'.short τ l k = (e'.r k : ℂ)) := by
  have hi := (P.lifts i).read F (P.sections i) h₂ τ hν hv odd hw hw' E q
  have hj := (P.lifts j).read F (P.sections j) h₂ τ hν hv odd hw hw' E' q'
  have hζ : (S j).ζ = (S i).ζ := (P.lifts j).generator.symm.trans (P.lifts i).generator
  exact ⟨hi.1, hj.1.trans (congrArg (fun z : Kˣ => τ (σ z)) hζ), hi.2, hj.2⟩

end Nominations
end SectionConjecture.LogBound.MarkedCharts.LevelFactors
