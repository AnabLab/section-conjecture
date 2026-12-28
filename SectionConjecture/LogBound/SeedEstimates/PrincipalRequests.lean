import SectionConjecture.LogBound.SeedEstimates.SharedReturns
import SectionConjecture.LogBound.SeedEstimates.PrincipalDesks
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import SectionConjecture.LogBound.SeedCategory.PacketReference
import SectionConjecture.LogBound.SeedCategory.Companion

/-!
# Transport pairs over one principal refinement

For #2721 and trperiod 1129–1157. After refining the initial desk,
the coefficients of the terminal diagram must be read in the scale
field. The same map realizes the arrows and every prescribed pair.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport Period Nonstandard Grid SeedCategory FlagRealization
open scoped Classical LaurentSeries

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {d : Subtype P}
    {Z : SystemData} {j : Pass d.1 Z.X.H}

/-- Systems on the same box with new panels keep the original return
on the nose. The panel, its basis and its weights may all vary. -/
theorem SharedReturns.of_companions {N : Generators d}
    (h : ∀ X f, N X f → ∃ (n : FI) (V : Panel 2 Z.X.H n) (w e : n → ℤ)
      (ω : Form Z.i n) (k : ℕ), X = companion Z V w e ω k ∧ HEq f j) :
    SharedReturns N Z j := by
  intro X f hx
  obtain ⟨n, V, w, e, ω, k, rfl, eq⟩ := h X f hx
  have eq' : f = j := eq_of_heq eq
  subst f
  exact ⟨⟨id, id, id, le_rfl, fun _ => rfl, fun _ h => h, fun _ => ⟨rfl, rfl, rfl⟩⟩,
    fun _ => rfl⟩

section

variable [Tangent.Current] [HodgeMetric.Rules] {ι : Type} [Finite ι]
    {D₀ : Desk K} {d E : Subtype (principal D₀)} {N : Generators d} {B : Tests N}
    {j : Pass d.1 Z.X.H}

/-- One lift to the scale field before choosing any of the measured
picks. The finite extra set T is available for further coefficient tests. -/
theorem principal_references {I : Type} [Finite I] (q : I → PairRequest B E)
    (orders : ∀ a, (q a).Ordered) (good : Z.X.Good) (share : SharedReturns N Z j)
    (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) :
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale}, Nonempty S.Pick →
      ∀ {s : Head ☆Z} {v : S.Pick → Jump ☆Z} (mark : S.Pick → ★(EmbeddingReturn E.1)),
      Availability.Stage S ☆Z s v →
      (∀ p, ☆((⬡(mark p)).pass (j.comp (Desk.arrow (show d.1 ≤ E.1 from i))) = ⬡(v p))) →
      ∃ ψ : E.1.A →+* S.K, (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(E.1.eval (⬡(mark p)).y r)) ∧
        (∀ t : Plan D.φ D.root.n D.root.shot D.root.flag, D.Exhibits t →
          (Stage.mk ψ mark).entries t) ∧
        ∀ measured : Set S.Pick, (∀ p ∈ measured, LowJump ☆Z S.k (v p)) →
        ∀ a, ∃ w : S.Pick → Jump ☆(q a).X,
          (∀ p, ☆(((q a).chain.back ⬡(mark p)).pass (q a).f = ⬡(w p))) ∧
          Nonempty ((q a).Reference (Stage.mk ψ mark) measured w) := by
  obtain ⟨U, hu, refs⟩ := shared_references q orders good share i
  have hf : (j.comp (Desk.arrow (show d.1 ≤ E.1 from i))).Principal :=
    hj.comp (principal.transition d.property E.property i)
  have values := D.principal_values hφ Z good _ hf (T ∪ U) (fin.union hu)
  eventually M =>
  intro _ _ _ _ S hp s v mark st hv
  obtain ⟨ψ, reads, arrows⟩ := ‡values hp mark st hv
  refine ⟨ψ, fun p r hr => reads p r (Or.inl hr), arrows, ?_⟩
  intro measured low
  obtain ⟨p⟩ := hp
  exact ‡refs (Stage.mk ψ mark) measured st hv low p (fun a ha => reads p a (Or.inr ha))

omit [Tangent.Current] [HodgeMetric.Rules] in
private theorem at_home (H : Hall) (r : H.A) (X : SystemData) (f : Pass H X.X.H) :
    ∀ᵂ M, ∀ [AutWorld M] {S : Transport.Scale} {s : Head ☆X} {v : S.Pick → Jump ☆X}
      (mark : S.Pick → ★(EmbeddingReturn H)), Availability.Stage S ☆X s v →
      (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) →
      ∀ (p : S.Pick) (x : S.K),
      S.twist p x = ☆(H.eval (⬡(mark p)).y r) →
      S.K.subtype x = ☆(H.eval (⬡(mark p)).x r) := by
  eventually M =>
  intro _ S s v mark st hv p x eq
  have hop := st.jump p
  unfold RightJump at hop
  have e := hv p
  change autApp p.aut (S.K.subtype x) = _ at eq
  unfold autApp at eq
  transfer +merge [e, hop, eq]
  have h := congrArg EmbeddingReturn.φ e
  simp only [EmbeddingReturn.pass] at h
  rename_i pick val
  apply pick.aut.injective
  rw [eq, ← EmbeddingReturn.via, RingHom.comp_apply, h, hop.2.1]
  rfl

universe z v

variable {n : FI} {Y : EmbeddingReturn E.1 → PointComparison n}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ n}

/-- The ordered inputs of the generated plan use one coefficient map for
all occurrences, on both sides of every return. The arrow calculation is
for this very plan, independently of how the presentation was chosen. -/
theorem plan_references (t : Plan (Plan.evaluations E.1) n Y F)
    (h : ∀ s ∈ t.inputs, admissible d B.selection E s)
    (orders : ∀ c l, ((requests.{z,v} t h c).ask l).Ordered)
    (good : Z.X.Good) (share : SharedReturns N Z j) (hj : j.Principal) (i : d ≤ E)
    (D : Bare E.1.A (EmbeddingReturn E.1) ι) (hφ : ∀ p, D.φ p = E.1.eval p.y)
    (T : Set E.1.A) (fin : T.Finite) :
    let q := requests.{z,v} t h
    ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] [BandRules M] [IndexWorld M]
      {S : Transport.Scale}, Nonempty S.Pick →
      ∀ {s : Head ☆Z} {v : S.Pick → Jump ☆Z} (mark : S.Pick → ★(EmbeddingReturn E.1)),
      Availability.Stage S ☆Z s v →
      (∀ p, ☆((⬡(mark p)).pass (j.comp (Desk.arrow (show d.1 ≤ E.1 from i))) = ⬡(v p))) →
      ∃ ψ : E.1.A →+* S.K, (∀ p, ∀ r ∈ T, S.K.subtype (ψ r) = ☆(E.1.eval (⬡(mark p)).x r) ∧
        S.twist p (ψ r) = ☆(E.1.eval (⬡(mark p)).y r)) ∧ (Stage.mk ψ mark).entries t ∧
        ∀ measured : Set S.Pick, (∀ p ∈ measured, LowJump ☆Z S.k (v p)) →
        ∀ c l, ∃ w : S.Pick → Jump ☆((q c).ask l).X,
          (∀ p, ☆((((q c).ask l).chain.back ⬡(mark p)).pass ((q c).ask l).f = ⬡(w p))) ∧
          Nonempty (((q c).ask l).Reference (Stage.mk ψ mark) measured w) := by
  intro q
  let Q : (Σ c, (q c).Slot) → PairRequest B E := fun a => (q a.1).ask a.2
  let entries (b : Σ i j, Arrow E.1.A i j) :=
    Set.range (fun ij : b.2.1.α × b.1.α => b.2.2.dr ij.1 ij.2)
  let A := ⋃ b ∈ {b | b ∈ t.arrows}, entries b
  have hA : A.Finite := t.arrows.finite_toSet.biUnion fun _ _ => Set.finite_range _
  have refs := principal_references Q (fun a => orders a.1 a.2) good share hj i D hφ
    (T ∪ A) (fin.union hA)
  have home := (Filter.eventually_all_finite fin).mpr fun r _ => at_home E.1 r Z (j.comp (Desk.arrow (show d.1 ≤ E.1 from i)))
  eventually M =>
  intro _ _ _ _ S hp s v mark st hv
  obtain ⟨ψ, reads, -, pairs⟩ := ‡refs hp mark st hv
  refine ⟨ψ, ?_, ?_, fun measured low c l => pairs measured low ⟨c, l⟩⟩
  · intro p r hr
    have eq := reads p r (Or.inl hr)
    exact ⟨‡home r hr mark st hv p _ eq, eq⟩
  · intro b hb p a l
    exact reads p _ (Or.inr (Set.mem_biUnion hb ⟨(a, l), rfl⟩))

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
