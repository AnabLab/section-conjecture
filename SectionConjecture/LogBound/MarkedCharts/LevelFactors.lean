import SectionConjecture.LogBound.MarkedCharts.DyadicCover
import SectionConjecture.LogBound.MarkedCharts.NamedSystems

/-!
# Full system and coordinate factors on one spread

Trmark 188–220 and 386–404. Index the system factors by the names in
the fixed diagram, and the power covers by the nonvanishing coordinates.
There is just one additional factor for the generator. None of these
choices uses the later lift, occurrence list, or embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open EtalePathAction (Line)
open LevelTorsors TorusCharts.LevelMarkings DyadicCover

variable {R I N : Type} [CommRing R] {x y : R →+* ℂ}
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1)))))
    (u : I → Rˣ)

/-- The actual factors, before translation to either centre. -/
def family : N ⊕ Option I → Type
  | .inl n => (F n).A
  | .inr none => RingAt (-1 : Rˣ) b
  | .inr (some i) => RingAt (u i) (b + 1)

instance ring : ∀ j, CommRing (family F u j)
  | .inl n => (F n).ring
  | .inr none => inferInstanceAs (CommRing (RingAt (-1 : Rˣ) b))
  | .inr (some i) => inferInstanceAs (CommRing (RingAt (u i) (b + 1)))

instance algebra : ∀ j, Algebra R (family F u j)
  | .inl n => (F n).alg
  | .inr none => inferInstanceAs (Algebra R (RingAt (-1 : Rˣ) b))
  | .inr (some i) => inferInstanceAs (Algebra R (RingAt (u i) (b + 1)))

instance finite : ∀ j, Module.Finite R (family F u j)
  | .inl n => (F n).finite
  | .inr none => DyadicCover.finite (-1 : Rˣ) b
  | .inr (some i) => DyadicCover.finite (u i) (b + 1)

theorem nonzero [Nontrivial R] (x : R →+* ℂ) : ∀ j, Nontrivial (family F u j)
  | .inl n => ((F n).nonempty x).some.toRingHom.domain_nontrivial
  | .inr none => DyadicCover.nonzero (-1 : Rˣ) b
  | .inr (some i) => DyadicCover.nonzero (u i) (b + 1)

theorem etale (h : IsUnit (2 : R)) : ∀ j, Algebra.Etale R (family F u j)
  | .inl n => (F n).etale
  | .inr none => DyadicCover.etale (-1 : Rˣ) b h
  | .inr (some i) => DyadicCover.etale (u i) (b + 1) h

/-- Read the same generator and coordinate slots in every fibre. -/
def roots (x : R →+* ℂ) :
    TorusActions.RootNames (family F u) x (fun i => Units.map x.toMonoidHom (u i)) (b + 1) where
  gen := .inr none
  ζ := root (-1 : Rˣ) b
  primitive := DyadicCover.primitive b
  name i := .inr (some i)
  unit i := root (u i) (b + 1)
  power i := DyadicCover.power (u i) (b + 1)

variable [ConnectedSpace (PrimeSpectrum R)] (ρ : ∀ n, Line x x →* GL (ι n) ℤ_[2])

/-- Choose all the frame torsors once, at the common long level. -/
def systems (hρ : ∀ n, Continuous (ρ n)) (b : ℕ) (u : I → Rˣ) :
    SystemNames (family (fun n => (exists_frameTorsor (ρ n) (hρ n) (b + 1)).choose) u)
      x N (b + 1) where
  index := Sum.inl
  size := ι
  monodromy := ρ
  cover n := (exists_frameTorsor (ρ n) (hρ n) (b + 1)).choose
  full n := (exists_frameTorsor (ρ n) (hρ n) (b + 1)).choose_spec
  identify _ := AlgEquiv.refl

/-- Put the chosen algebraic roots into a full tuple before any embedding,
without changing the nominated system sections. -/
def nominate {K : Type} [Field K] {a : R →+* K} (g : ∀ n, Sol a (F n).A)
    (ζ : Kˣ) (hz : ζ ^ (2 ^ b : ℕ) = Units.map a.toMonoidHom (-1 : Rˣ))
    (r : I → Kˣ) (hr : ∀ i, r i ^ (2 ^ (b + 1) : ℕ) = Units.map a.toMonoidHom (u i)) :
    Frames (family F u) a
  | .inl n => g n
  | .inr none => (values (-1 : Rˣ) b a).symm ⟨ζ, hz⟩
  | .inr (some i) => (values (u i) (b + 1) a).symm ⟨r i, hr i⟩

variable (p : Line x y) (d : I → ℂˣ)
    (hd : ∀ i, Units.map x.toMonoidHom (u i) * d i ^ (2 ^ (b + 1) : ℕ) =
      Units.map y.toMonoidHom (u i))

/-- Continue all system frames along one path, keeping the generator
and taking the prescribed root of each multiplicative increment. -/
def transport (p : Line x y) (hd : ∀ i, Units.map x.toMonoidHom (u i) *
    d i ^ (2 ^ (b + 1) : ℕ) = Units.map y.toMonoidHom (u i)) :
    Frames (family F u) x ≃ Frames (family F u) y :=
  Equiv.piCongrRight fun j => match j with
    | .inl n => EtalePathAction.sol (A := (F n).A) p
    | .inr none => carry (-1 : Rˣ) b (1 : ℂˣ) (by
        apply Units.ext
        simp)
    | .inr (some i) => carry (u i) (b + 1) (d i) (hd i)

variable (f : Frames (family F u) x)

/-- Each original wire is continued by the same system path. -/
theorem transport_system (n : N) :
    transport F u d p hd f (.inl n) =
      EtalePathAction.sol (A := (F n).A) p (f (.inl n)) := rfl

theorem transport_root (i : I) :
    ((roots F u y).long (transport F u d p hd f)).r i =
      ((roots F u x).long f).r i * d i :=
  carry_root (u i) (b + 1) (d i) (hd i) (f (.inr (some i)))

theorem transport_generator :
    ((roots F u y).long (transport F u d p hd f)).ζ = ((roots F u x).long f).ζ := by
  have h : Units.map x.toMonoidHom (-1 : Rˣ) * (1 : ℂˣ) ^ (2 ^ b : ℕ) =
      Units.map y.toMonoidHom (-1 : Rˣ) := by
    apply Units.ext
    simp
  exact (carry_root (-1 : Rˣ) b (1 : ℂˣ) h (f (.inr none))).trans (mul_one _)

/-- Read the nominated algebraic tuple at any place after continuation.
The same power reduces the generator and all coordinates to the short band. -/
theorem nominated {K : Type} [Field K] {a : R →+* K} (g : ∀ n, Sol a (F n).A)
    (ζ : Kˣ) (hz : ζ ^ (2 ^ b : ℕ) = Units.map a.toMonoidHom (-1 : Rˣ))
    (r : I → Kˣ) (hr : ∀ i, r i ^ (2 ^ (b + 1) : ℕ) = Units.map a.toMonoidHom (u i))
    (σ : K →+* ℂ) (w : Line (σ.comp a) y) (δ : I → ℂˣ)
    (hδ : ∀ i, Units.map (σ.comp a).toMonoidHom (u i) * δ i ^ (2 ^ (b + 1) : ℕ) =
      Units.map y.toMonoidHom (u i))
    {l : ℕ} (hl : l ≤ b + 1) :
    let t := nominate F u g ζ hz r hr
    let v := transport F u δ w hδ (fun j => (t j).map σ)
    let e := (roots F u y).atLevel hl v
    e.ζ = Units.map σ.toMonoidHom ζ ^ (2 ^ (b + 1 - l) : ℕ) ∧
    ∀ i, e.r i = (Units.map σ.toMonoidHom (r i) * δ i) ^ (2 ^ (b + 1 - l) : ℕ) := by
  intro t v e
  constructor
  · change ((roots F u y).long (transport F u δ w hδ _)).ζ ^ _ = _
    rw [transport_generator]
    congr 1
    apply Units.ext
    exact congrArg (fun z => σ (z.val : Kˣ))
      ((values (-1 : Rˣ) b a).apply_symm_apply ⟨ζ, hz⟩)
  · intro i
    change ((roots F u y).long (transport F u δ w hδ _)).r i ^ _ = _
    rw [transport_root]
    congr 2
    apply Units.ext
    exact congrArg (fun z => σ (z.val : Kˣ))
      ((values (u i) (b + 1) a).apply_symm_apply ⟨r i, hr i⟩)

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
