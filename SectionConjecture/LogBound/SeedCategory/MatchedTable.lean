import SectionConjecture.LogBound.JointPlan.Centres.GradingTapes
import SectionConjecture.LogBound.SeedCategory.PlanTable

/-!
# Both table tapes at a matched root

For #2721, StandardTree item 4. At a pick whose mark is the retained lift, read the
period matrix and the Hodge grading of the point comparison at that very lift. The
coefficient homomorphism is the one used for the entries of all marked arrows. The
ordered Laurent flag of the matched root is specialized before the Betti change.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open SectionConjecture.LogBound.SeedCategory.Pivot
open SectionConjecture.LogBound.Active.Stage (test)
open SectionConjecture.LogBound.JointPlan.Centres.TableTapes
open SectionConjecture.LogBound.ScalarCopy (Labels)
open OAI.AlgebraicGeometry.ZilberPink Availability Nonstandard Grid
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems.FormalFlags
open FlagInterpolation (Tape push)
open scoped LaurentSeries

variable {R P ι : Type} [CommRing R] {n : FI}

private theorem marked_label (n : FI) (z : n.α) :
    ∀ᵂ M, ∀ x : (Labels.columns n).E,
      ☆((⟨⬡(Labels.columns n), x⟩ : Σ k : FI, k.α) = ⟨n, z⟩) → ☆(x = z) := by
  eventually M =>
  intro x hx
  unfold Labels.columns at *
  transfer +merge [hx]
  exact eq_of_heq (Sigma.mk.inj hx).2

/-- The ordered coordinates in a match give exactly the labels of the table. -/
theorem Coordinates.labels (n : FI) :
    ∀ᵂ M, ∀ e : n.α ≃ (Labels.columns n).E, Coordinates n e → ∀ z, ☆(⬡(e z) = z) := by
  refine (Filter.eventually_all.mpr (marked_label n)).mono ?_
  intro M ev _ e he z
  have h := he.2 z
  rw [toIx_self_apply] at h
  exact ev z (e z) h

private theorem marked_coordinate (φ : P → R →+* ℂ) (ρ : ℕ → P) (v : R) :
    ∀ᵂ M, ∀ (m : ★ P) (i : ★ ℕ), ☆(m = ρ i) →
      (☆(φ m v) : ★ ℂ) = ✧(φ (ρ i) v) := by
  eventually M =>
  intro m i hm
  transfer [hm]
  rw [hm]

-- Keep the internal frame in both projections, as in `fromPointComparison`.
private def pointPeriod [World] {I : Type} [FrameIx I] (D : internalDiagram I) :
    iGL ℂ I := ✧D.P

private def pointGrading [World] {I : Type} [FrameIx I] (D : internalDiagram I) :
    iGL ℂ I := ✧D.H

private theorem marked_comparison (B : P → PointComparison n) (ρ : ℕ → P) :
    ∀ᵂ M, ∀ [Fintype (Labels.columns n).E] (D : internalDiagram (Labels.columns n).E)
      (m : ★ P) (i : ★ ℕ), ☆(m = ρ i) →
      ☆((⟨⬡(Labels.columns n), D⟩ : Σ k : FI, PointComparison k) = ⟨n, B m⟩) →
      (asGL ℂ (Labels.columns n).E (pointPeriod D)).val =
        asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧((B (ρ i)).P.val) ∧
      asGL ℂ (Labels.columns n).E (pointGrading D) = asGL ℂ (Labels.columns n).E ✧((B (ρ i)).H) := by
  eventually M =>
  intro _ D m i hm hd
  have eq : D = ✧(B (ρ i)) := by
    unfold Labels.columns at *
    transfer +merge [hm, hd]
    rw [← hm]
    exact eq_of_heq (Sigma.mk.inj hd).2
  rw [‡(asGL_val ℂ), eq]
  unfold pointPeriod pointGrading Labels.columns
  constructor <;> congr 1 <;> transfer +merge <;> rfl

variable [Tangent.Current] {φ : P → R →+* ℂ} {B : P → PointComparison n}
  {F : FlagFamily R n}

/-- The same chart lift gives the marked arrow entries and both root table identities.
The matching hypothesis supplies the actual period and grading matrices in the ordered
frame. The dormant flag is read from that grading, independently of the active flag. -/
theorem Plan.lift_tables [Finite ι] [IsNoetherianRing R] (d : Plan φ n B F)
    (h : ∀ s ∈ d.inputs, s.seed.OnChart)
    (π : MvPolynomial ι ℚ →+* R) (hπ : Function.Surjective π)
    (ρ : ℕ → P) (retained : Set ℕ) (b : Matrix n n ℂ) (eA eD : ℕ → Tape ℂ n)
    (ha : ∀ l ∈ retained, eA l = push (b * (B (ρ l)).P.val) (F ℂ (φ (ρ l))).sp)
    (hd : ∀ l ∈ retained, eD l = push b (B (ρ l)).M.F) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [AutWorld M] [Fintype (Labels.columns n).E]
      {S : Transport.Scale} [Nonempty S.Pick] (mark : S.Pick → ★ P) (x : ι → S.K),
      (∀ p j, S.twist p (x j) = ☆(φ ⬡(mark p) (π (MvPolynomial.X j)))) →
      ∃ ψ : R →+* S.K, (∀ j, ψ (π (MvPolynomial.X j)) = x j) ∧
        (Stage.mk ψ mark).entries d ∧
        ∀ (X : ComparisonFamily S.diagram (Labels.columns n).E)
          (Y : ModuleFlag S.K⸨X⸩ (Labels.columns n).E), (Stage.mk ψ mark).matches n B F X Y →
        ∀ (i : ★ ℕ) (p : S.Pick), test retained i → ☆(⬡(mark p) = ρ i) →
        ∀ {N : ℕ}, Casts (X.H p) N →
        push (asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧b * (X.P p).val)
          (Y.sp.vecScale (S.twist p)) = asFlt ℂ (Labels.columns n).E ✧(eA i) ∧
        push (asMat ℂ (Labels.columns n).E (Labels.columns n).E ✧b) (quiescent (X.H p)) =
          asFlt ℂ (Labels.columns n).E ✧(eD i) := by
  have a := d.lift_active h π hπ (fun l => φ (ρ l)) retained b
    (fun l => (B (ρ l)).P.val) eA ha
  have g := dormant_asFlt (Z := n) b (fun l => (B (ρ l)).H) eD retained
    (fun l hl => by rw [PointComparison.H, quiescent_mu]; exact hd l hl)
  have c := Filter.eventually_all.mpr fun j : ι => marked_coordinate φ ρ (π (MvPolynomial.X j))
  have t := marked_comparison B ρ
  have r := Coordinates.labels n
  refine ((((a.and g).and c).and t).and r).mono ?_
  intro M ev _ _ _ _ _ S _ mark x hx
  obtain ⟨ψ, hψ, read, active⟩ := ev.1.1.1.1 mark x hx
  refine ⟨ψ, hψ, read, ?_⟩
  rintro X Y ⟨e, C, he, hc, rfl, rfl⟩ i p hi hm N cast
  obtain ⟨hp, hg⟩ := ev.1.2 (C p) (mark p) i hm (hc p)
  unfold pointPeriod at hp
  unfold pointGrading at hg
  simp only [ComparisonFamily.fromPointComparison, Diagram.ofIn] at cast ⊢
  rw [hg] at cast
  constructor
  · rw [hp]
    exact active i p hi (fun j => (hx p j).trans (ev.1.1.2 j (mark p) i hm)) e (ev.2 e he)
  · rw [hg]
    exact ev.1.1.1.2 i hi cast

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
