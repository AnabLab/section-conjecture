import SectionConjecture.LogBound.MarkedCharts.Simultaneous

/-!
# Realizing the named root transport by one path

Trmark 397–425. Sections can be specified by their distinguished
roots in the connected ring of parameters. Match the chosen values
only at the start, and the prescribed multipliers at the end.
The same path acts on every system and on all these power covers.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence Polynomial
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings EtalePathAction DyadicCover

variable {R S : Type} [CommRing R] [CommRing S]
    [ConnectedSpace (PrimeSpectrum R)] [ConnectedSpace (PrimeSpectrum S)]
    (σ : R →+* S) (x y : S →+* ℂ)

omit [ConnectedSpace (PrimeSpectrum S)] in
private theorem on_power (p : Line (x.comp σ) (y.comp σ)) (u : Rˣ) (b : ℕ)
    [Module.Finite R (RingAt u b)] [Algebra.Etale R (RingAt u b)]
    (hp : ∀ s : Sol σ (RingAt u b), sol p (s.map x) = s.map y)
    (t : Sol (x.comp σ) (RingAt u b)) (r : S) (hr : r ^ (2 ^ b : ℕ) = σ u)
    (d : ℂˣ) (hd : Units.map (x.comp σ).toMonoidHom u * d ^ (2 ^ b : ℕ) =
      Units.map (y.comp σ).toMonoidHom u)
    (hx : x r = t (root u b)) (hy : y r = x r * d) :
    sol p t = carry u b d hd t := by
  have he : eval₂ σ r (X ^ (2 ^ b : ℕ) - C (u : R)) = 0 := by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hr, sub_self]
  let s : Sol σ (RingAt u b) := ⟨AdjoinRoot.lift _ _ he, fun _ => AdjoinRoot.lift_of he⟩
  have hs : s (root u b) = r := AdjoinRoot.lift_root he
  have ht : s.map x = t := by
    apply (values u b _).injective
    apply Subtype.ext
    apply Units.ext
    change x (s (root u b)) = t (root u b)
    rw [hs, hx]
  rw [← ht, hp]
  apply (values u b _).injective
  apply Subtype.ext
  change Units.map (s.map y).toRingHom.toMonoidHom (root u b) =
    Units.map (carry u b d hd (s.map x)).toRingHom.toMonoidHom (root u b)
  rw [carry_root]
  apply Units.ext
  change y (s (root u b)) = x (s (root u b)) * d
  rw [hs, hy]

variable {N I : Type} {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

omit [ConnectedSpace (PrimeSpectrum S)] in
/-- The componentwise formula holds on every path transporting the
parameter sections. This allows a single path upstairs to be used
for the different base rings of the vertex diagrams. -/
theorem level_on_path (h₂ : IsUnit (2 : R))
    (t : Frames (family F u) (x.comp σ))
    (d : I → ℂˣ) (hd : ∀ i, Units.map (x.comp σ).toMonoidHom (u i) *
      d i ^ (2 ^ (b + 1) : ℕ) = Units.map (y.comp σ).toMonoidHom (u i))
    (c : S) (hc : c ^ (2 ^ b : ℕ) = -1)
    (cx : x c = ((roots F u (x.comp σ)).long t).ζ) (cy : y c = x c)
    (r : I → S) (hr : ∀ i, r i ^ (2 ^ (b + 1) : ℕ) = σ (u i))
    (rx : ∀ i, x (r i) = ((roots F u (x.comp σ)).long t).r i)
    (ry : ∀ i, y (r i) = x (r i) * d i)
    (p : Line (x.comp σ) (y.comp σ))
    (hp : ∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
      (s : Sol σ A), sol p (s.map x) = s.map y) :
    letI := etale F u h₂
    ∀ j, sol p (t j) = transport F u d p hd t j := by
  have := etale F u h₂
  rintro (n | ⟨⟩ | i)
  · rfl
  · have := DyadicCover.finite (-1 : Rˣ) b
    have := DyadicCover.etale (-1 : Rˣ) b h₂
    exact on_power σ x y p (-1 : Rˣ) b (hp _) (t (.inr none)) c
      (by change _ = σ (-1); rw [hc, map_neg, map_one]) 1
      (by apply Units.ext; simp) cx (by simp [cy])
  · have := DyadicCover.finite (u i) (b + 1)
    have := DyadicCover.etale (u i) (b + 1) h₂
    exact on_power σ x y p (u i) (b + 1) (hp _) (t (.inr (some i))) (r i) (hr i)
      (d i) (hd i) (rx i) (ry i)

/-- Realize the componentwise formula by one path. The first conclusion
covers all the tested maps and system sections in the same parameter ring,
including any additional covers. The second covers the whole tuple. -/
theorem simultaneous_level (h₂ : IsUnit (2 : R))
    (t : Frames (family F u) (x.comp σ))
    (d : I → ℂˣ) (hd : ∀ i, Units.map (x.comp σ).toMonoidHom (u i) *
      d i ^ (2 ^ (b + 1) : ℕ) = Units.map (y.comp σ).toMonoidHom (u i))
    (c : S) (hc : c ^ (2 ^ b : ℕ) = -1)
    (cx : x c = ((roots F u (x.comp σ)).long t).ζ) (cy : y c = x c)
    (r : I → S) (hr : ∀ i, r i ^ (2 ^ (b + 1) : ℕ) = σ (u i))
    (rx : ∀ i, x (r i) = ((roots F u (x.comp σ)).long t).r i)
    (ry : ∀ i, y (r i) = x (r i) * d i) :
    letI := etale F u h₂
    ∃ p : Line (x.comp σ) (y.comp σ),
      (∀ (A : Type) [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
        (s : Sol σ A), sol p (s.map x) = s.map y) ∧
      ∀ j, sol p (t j) = transport F u d p hd t j := by
  obtain ⟨p, hp⟩ := simultaneous σ x y
  exact ⟨p, hp, level_on_path σ x y F u h₂ t d hd c hc cx cy r hr rx ry p hp⟩

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
