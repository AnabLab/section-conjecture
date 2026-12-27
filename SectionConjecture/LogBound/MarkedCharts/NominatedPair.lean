import SectionConjecture.LogBound.MarkedCharts.LongNomination

/-!
# One nominated pair at a finite place

Trmark 386–404. The system sections and the two tuples of long roots
are fixed before the place. The two evaluation points may differ on
the spread. Only the original point coordinates must agree there.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings PadicSchanuel.Radicals
open EtalePathAction (Line)
open TorusActions

variable {K : Type} [Field K] [IsAlgClosed K]
    {R N I : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b l : ℕ} (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

/-- Read an arc tuple over the common evaluated coordinates, keeping
every named factor and its distinguished unit. -/
def overCommon {x y : R →+* ℂ} (h : ∀ i, y (u i) = x (u i)) :
    RootNames (family F u) y (fun i => Units.map x.toMonoidHom (u i)) (b + 1) where
  gen := (roots F u y).gen
  ζ := (roots F u y).ζ
  primitive := (roots F u y).primitive
  name := (roots F u y).name
  unit := (roots F u y).unit
  power i s := ((roots F u y).power i s).trans (Units.ext (h i))

/-- The hypotheses on the markings for the two receiver ends follow
from the local branches and the coordinate evaluations. In particular
the choice of generator is independent of the two system paths. -/
theorem nominated_pair {a c : R →+* K}
    (g : ∀ n, Sol a (F n).A) (k : ∀ n, Sol c (F n).A)
    (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i))) (hl : l ≤ b + 1) :
    ∃ (t : Frames (family F u) a) (t' : Frames (family F u) c)
      (s' : Endpoint (2 ^ l) (fun i => Units.map c.toMonoidHom (u i))),
      s'.ζ = s.ζ ∧ (∀ n, t (.inl n) = g n ∧ t' (.inl n) = k n) ∧
      ∀ (σ : K →+* ℂ) (x y : R →+* ℂ) (p : Line (σ.comp a) x) (q : Line (σ.comp c) y)
        (v : AbsoluteValue ℂ ℝ), IsNonarchimedean v → v 2 = 1 →
      ∀ z r z' r' : I → ℂ, (∀ i, Branch (2 ^ l) v (z i) (r i)) →
        (∀ i, Branch (2 ^ l) v (z' i) (r' i)) →
        (∀ i, σ (a (u i)) * (1 + z i) = x (u i)) →
        (∀ i, σ (c (u i)) * (1 + z' i) = y (u i)) →
      ∀ h : ∀ i, y (u i) = x (u i),
      ∃ (δ ε : I → ℂˣ)
        (hδ : ∀ i, Units.map (σ.comp a).toMonoidHom (u i) *
          δ i ^ (2 ^ (b + 1) : ℕ) = Units.map x.toMonoidHom (u i))
        (hε : ∀ i, Units.map (σ.comp c).toMonoidHom (u i) *
          ε i ^ (2 ^ (b + 1) : ℕ) = Units.map y.toMonoidHom (u i)),
        let f := transport F u δ p hδ (fun j => (t j).map σ)
        let f' := transport F u ε q hε (fun j => (t' j).map σ)
        let e := (roots F u x).atLevel hl f
        let e' := (overCommon F u h).atLevel hl f'
        (∀ i, Branch (2 ^ (b + 1)) v (z i) (δ i) ∧ Branch (2 ^ (b + 1)) v (z' i) (ε i)) ∧
        (e.ζ : ℂ) = σ (s.ζ : K) ∧ (e'.ζ : ℂ) = σ (s.ζ : K) ∧
        (∀ i, σ (s.r i) * r i = (e.r i : ℂ)) ∧
        (∀ i, σ (s'.r i) * r' i = (e'.r i : ℂ)) := by
  obtain ⟨ζ, hz, he⟩ := extend_generator s.primitive hl
  obtain ⟨s', hs'⟩ := Endpoint.choose (fun i => Units.map c.toMonoidHom (u i)) s.primitive
  obtain ⟨t, ht, h₀⟩ := from_short F u g ζ hz s hl
  obtain ⟨t', ht', h₁⟩ := from_short F u k ζ hz s' hl
  refine ⟨t, t', s', hs', fun n => ⟨ht n, ht' n⟩, ?_⟩
  intro σ x y p q v hv odd z r z' r' hr hr' hx hy h
  obtain ⟨δ, hδ, b₀, w₀, m₀⟩ := h₀ σ x p v hv odd z r hr hx
  obtain ⟨ε, hε, b₁, w₁, m₁⟩ := h₁ σ y q v hv odd z' r' hr' hy
  refine ⟨δ, ε, hδ, hε, fun i => ⟨b₀ i, b₁ i⟩, ?_, ?_,
    fun i => (m₀ i).symm, fun i => (m₁ i).symm⟩
  · exact w₀.trans (congrArg σ (congrArg Units.val he))
  · exact w₁.trans (congrArg σ (congrArg Units.val he))

end SectionConjecture.LogBound.MarkedCharts.LevelFactors
