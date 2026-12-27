import SectionConjecture.LogBound.MarkedCharts.FixedSheets
import SectionConjecture.LogBound.SeedEstimates.PairedLegs

/-!
# Both marked paths from paths in a single open downstairs

For trmark 97–151 take the finite étale pullback on the common open.
Each lift at the origin has its original marking. Once these are given,
the smallness of the two paths is imposed only downstairs. The two sides
need not use the same lift at the origin.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open JointPlan.Centres

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {D : Subtype P} {ι : Type} [Finite ι]
    {S E k : Type} [CommRing S] [CommRing E] [Algebra S E]
    [Field k] [IsAlgClosed k] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E]

/-- Use all origin sheets and the prescribed lift in the middle. The
two lifted paths, marked paths and the two branch witnesses refer to
the same common and arc labels. -/
theorem desk_legs (s : LivePlan ok D) (π : MvPolynomial ι ℚ →+* D.1.A)
    (onto : Function.Surjective π) {J : Type} [Finite J] [Nonempty J]
    (y : J → D.1.Mark) (r : D.1.A) (hr : ∀ j, D.1.eval (y j) r ≠ 0)
    (o : Sol (algebraMap ℤ ℂ) S) (φ : D.1.A →+* E)
    (origins : ∀ z : Sol (algebraMap ℤ ℂ) E, z.restrict S = o →
      ∃ j, z.toRingHom.comp φ = D.1.eval (y j)) :
    ∃ (W : Set D.1.Mark) (V : Set (Sol (algebraMap ℤ ℂ) S)),
      W.Nonempty ∧ IsCompact W ∧ (∀ t ∈ W, D.1.eval t r ≠ 0) ∧ o ∈ V ∧ IsOpen V ∧
      ∀ (L : LiftPairing (S := S) E k) (i : ℕ) (v : k →+* ℂ) (x : L.Γ i)
        (mid : Bool → Sol (algebraMap ℤ ℂ) E) (f a : Bool → C(unitInterval, V)),
        (mid false).toRingHom = (L.commonAt i v x).toRingHom →
        (mid true).toRingHom = (L.arcAt i v x).toRingHom →
        (∀ e, (f e 0).val = o) → (∀ e, (f e 1).val = (mid e).restrict S) →
        (∀ e, (a e 0).val = (mid e).restrict S) →
        ∃ (idx : Bool → J) (ρ : Bool → EmbeddingReturn D.1)
          (g h : Bool → C(unitInterval, D.1.Mark))
          (p q : Bool → C(unitInterval, Sol (algebraMap ℤ ℂ) E)),
          (∀ e, g e 0 = y (idx e) ∧ h e 0 = g e 1 ∧ (ρ e).y = h e 1 ∧
            p e 1 = mid e ∧ q e 0 = mid e) ∧
          (∀ e t, (p e t).restrict S = (f e t).val ∧ (q e t).restrict S = (a e t).val ∧
            D.1.eval (g e t) = (p e t).toRingHom.comp φ ∧
            D.1.eval (h e t) = (q e t).toRingHom.comp φ ∧ g e t ∈ W ∧ h e t ∈ W) ∧
          (∀ e, (ρ e).y ∈ W) ∧
          Nonempty ((s.table π onto).Branch (RingHom.id E) φ (L.commonAt i v x).toRingHom
            (fun t => (a false t).val.toRingHom) (ρ false)) ∧
          Nonempty ((s.table π onto).Branch (RingHom.id E) φ (L.arcAt i v x).toRingHom
            (fun t => (a true t).val.toRingHom) (ρ true)) := by
  classical
  obtain ⟨W, F, δ, ne, compact, reg, pos, read⟩ :=
    s.paired_legs (S := S) (E := E) (k := k) (U := E) π onto y r hr
  obtain ⟨V, ho, hv, lift⟩ := MarkedCharts.short_legs o (F.image φ) pos
  refine ⟨W, V, ne, compact, reg, ho, hv, ?_⟩
  intro L i v x mid f a first second start approach move
  choose p q top left right both using fun e =>
    lift (mid e) (f e) (a e) (start e) (approach e) (move e)
  choose idx read₀ using fun e => origins (p e 0) (top e)
  have bounds (e) (t) (b) (hb : b ∈ F) :=
    (both e t).2.2 (φ b) (Finset.mem_image_of_mem φ hb)
  obtain ⟨ρ, g, h, mark, eval, win, common, arc⟩ :=
    read L i v x (RingHom.id E) φ idx (fun e t => (a e t).val.toRingHom)
      (fun e t => (p e t).toRingHom.comp φ) (fun e t => (q e t).toRingHom)
      (fun e b => (Sol.continuous_apply (φ b)).comp (p e).continuous)
      (fun e b => (Sol.continuous_apply b).comp (q e).continuous)
      read₀ (fun e => by rw [left, right]) (by rw [right]; exact first)
      (by rw [right]; exact second)
      (fun e t => congrArg Sol.toRingHom (both e t).2.1)
      (fun e t b hb => by rw [← read₀]; exact (bounds e t b hb).1)
      (fun e t b hb => by rw [← read₀]; exact (bounds e t b hb).2)
  exact ⟨idx, ρ, g, h, p, q, fun e => ⟨(mark e).1, (mark e).2.1, (mark e).2.2,
    left e, right e⟩, fun e t => ⟨(both e t).1, (both e t).2.1, eval e t⟩, win, common, arc⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary.LivePlan
