import SectionConjecture.LogBound.SeedCategory.PacketReference
import SectionConjecture.LogBound.SeedCategory.MatchedTable
import SectionConjecture.LogBound.SeedEstimates.Window

/-!
# Read a retained display with the packet reference lift

For #2721, trperiod 1145–1155 and trmark 95–111. The chart tests at home,
the returns, the arrow matrices and both moving tapes use one homomorphism
on the whole coefficient ring, even if the chosen chart tests omit generators.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard Grid
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems FormalFlags
open FlagInterpolation (Tape push)
open SectionConjecture.LogBound.Active.Stage (test)
open SectionConjecture.LogBound.ScalarCopy.Labels (columns)
open SectionConjecture.LogBound.SeedCategory.Pivot
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] [Finite ι] [Tangent.Current]

/-- The one packet lift at the reference, read at every pick matching a retained centre. -/
theorem Bare.packetTables (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (hd : D.Exhibits d) (hc : ∀ s ∈ D.inputs, s.seed.OnChart)
    (X : SystemData) (hX : X.X.Good)
    (a : R →+* X.X.H.A) (j : P → EmbeddingReturn X.X.H)
    (hφ : ∀ z, D.φ z = (X.X.H.eval (j z).y).comp a)
    (w : D.Window d) (ρ : ℕ → P) (retained : Set ℕ)
    (eA eD : ℕ → Tape ℂ D.root.n)
    (h : ∀ l ∈ retained, w.Ordinary (ρ l) (eA l) (eD l)) (T : Set R) (hT : T.Finite) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [Fintype (columns D.root.n).E]
      {S : Transport.Scale} [Nonempty S.Pick]
      (s : Head ☆X) (v : S.Pick → Jump ☆X) (mark : S.Pick → ★P),
      Availability.Stage S ☆X s v → (∀ p, ☆(j ⬡(mark p) = ⬡(v p))) →
      ∃ (x : ι → S.K) (ψ : R →+* S.K),
        (∀ i, S.K.subtype (x i) = ☆(X.X.H.eval s (a (D.π (MvPolynomial.X i))))) ∧
        (∀ p i, S.twist p (x i) = ☆(D.φ ⬡(mark p) (D.π (MvPolynomial.X i)))) ∧
        (∀ i, ψ (D.π (MvPolynomial.X i)) = x i) ∧
        (∀ r ∈ T, S.K.subtype (ψ r) = ☆(X.X.H.eval s (a r))) ∧
        (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(D.φ ⬡(mark p) r)) ∧
        (Stage.mk ψ mark).entries d ∧
        ∀ (U : ComparisonFamily S.diagram (columns D.root.n).E)
          (Y : ModuleFlag S.K⸨X⸩ (columns D.root.n).E),
          (Stage.mk ψ mark).matches D.root.n D.root.shot D.root.flag U Y →
        ∀ (i : ★ℕ) (p : S.Pick), test retained i → ☆(⬡(mark p) = ρ i) →
        ∀ {N : ℕ}, Casts (U.H p) N →
        let b := asMat ℂ (columns D.root.n).E (columns D.root.n).E ✧(w.b.val)
        push (b * (U.P p).val) (Y.sp.vecScale (S.twist p)) =
          asFlt ℂ (columns D.root.n).E ✧(eA i) ∧
        push b (quiescent (U.H p)) = asFlt ℂ (columns D.root.n).E ✧(eD i) := by
  let : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ D.π D.onto
  have ref := D.packetReference d hd X hX a j hφ T hT
  have table := d.lift_tables (by rw [hd.inputs]; exact hc) D.π D.onto ρ retained
    w.b.val eA eD (fun l hl => (h l hl).2.2.1)
    (fun l hl => by
      have hg := (h l hl).2.2.2.1
      rwa [PointComparison.H, quiescent_mu] at hg)
  refine (ref.and table).mono ?_
  intro M ev _ _ _ _ S hp s v mark st hj
  obtain ⟨x, ψ, gen, hx, hψ, home, landing, arrows⟩ := ev.1 hp s v mark st hj
  obtain ⟨θ, hθ, _, reads⟩ := ev.2 mark x hx
  have eq : θ = ψ := lift_at_centre_unique D.π D.onto fun i => (hθ i).trans (hψ i).symm
  subst θ
  exact ⟨x, ψ, gen, hx, hψ, home, landing, arrows, reads⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
