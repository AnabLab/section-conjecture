import SectionConjecture.LogBound.SeedEstimates.MovingDiagram
import SectionConjecture.LogBound.SeedCategory.CoefficientLift
import SectionConjecture.LogBound.SeedCategory.Stage
import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.DerivationTest
import OAI.AlgebraicGeometry.ZilberPink.Period.FieldVelocity

/-!
# Packet reference of the moving diagram

For #2721, trperiod 1145–1155 and trmark 95–111. Use the packet of a good
system on the chosen spread itself. Its home and its prescribed returns
read every chart test and all the arrows in the same field.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard Grid
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

variable {R P ι : Type} [CommRing R] [Finite ι] [Tangent.Current]

/-- One reference point and the prescribed returns, with the tests fixed before the world.
The home equalities serve the chart at the paired inputs. The entries serve the evaluation
of precisely the chosen plan. No hypothesis is imposed at a displaced complex centre. -/
def Bare.PacketReference (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (X : SystemData) (a : R →+* X.X.H.A) (j : P → EmbeddingReturn X.X.H) : Prop :=
  ∀ (T : Set R), T.Finite →
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, Nonempty S.Pick →
      ∀ (s : Head ☆X) (v : S.Pick → Jump ☆X) (mark : S.Pick → ★P),
      Availability.Stage S ☆X s v →
      (∀ p, ☆(j ⬡(mark p) = ⬡(v p))) →
      ∃ (x : ι → S.K) (ψ : R →+* S.K),
        (∀ i, S.K.subtype (x i) = ☆(X.X.H.eval s (a (D.π (MvPolynomial.X i))))) ∧
        (∀ p i, S.twist p (x i) = ☆(D.φ ⬡(mark p) (D.π (MvPolynomial.X i)))) ∧
        (∀ i, ψ (D.π (MvPolynomial.X i)) = x i) ∧
        (∀ r ∈ T, S.K.subtype (ψ r) = ☆(X.X.H.eval s (a r))) ∧
        (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(D.φ ⬡(mark p) r)) ∧
        (Stage.mk ψ mark).entries d

open SectionConjecture.LogBound.SeedCategory
open FlagGeneration FlagRealization GeometricDetection

/-- Fix the chart tests and all entries of the prescribed arrow list together.
The list comparison for the chosen plan keeps repeated occurrences. -/
theorem Bare.lifts (D : Bare R P ι) : D.Lifts := by
  intro T hT
  let entries (b : Σ i j, Arrow R i j) :=
    Set.range (fun ij : b.2.1.α × b.1.α => b.2.2.dr ij.1 ij.2)
  let A := ⋃ b ∈ {b | b ∈ D.arrows}, entries b
  have hA : A.Finite := D.arrows.finite_toSet.biUnion fun _ _ => Set.finite_range _
  refine (Pivot.lift_at_marks D.φ D.π D.onto (T ∪ A) (hT.union hA)).mono ?_
  intro M ev _ _ _ S hp mark x hx
  obtain ⟨ψ, hψ, read⟩ := ev S.twist mark x hx
  refine ⟨ψ, hψ, fun p r hr => read p r (Or.inl hr), ?_⟩
  intro d hd b hb p i j
  rw [hd.arrows] at hb
  exact read p _ (Or.inr (Set.mem_biUnion hb ⟨(i, j), rfl⟩))

omit [Tangent.Current] in
private theorem reference_value (X : SystemData) (hX : X.X.Good)
    (a : R →+* X.X.H.A) (j : P → EmbeddingReturn X.X.H)
    (φ : P → R →+* ℂ) (hφ : ∀ z, φ z = (X.X.H.eval (j z).y).comp a) (r : R) :
    ∀ᵂ M, ∀ [AutWorld M] {S : Transport.Scale} {s : Head ☆X} {v : S.Pick → Jump ☆X}
      (mark : S.Pick → ★P), Availability.Stage S ☆X s v →
      (∀ p, ☆(j ⬡(mark p) = ⬡(v p))) →
      ∃ y : S.K, S.K.subtype y = ☆(X.X.H.eval s (a r)) ∧
        ∀ p, S.twist p y = ☆(φ ⬡(mark p) r) := by
  obtain ⟨k, hk⟩ := root_reach X.X hX (a r)
  eventually M =>
  intro _ S s v mark st hj
  have l := ‡(limitedSize_fixed X hX)
  have := ‡finite_index l
  choose w hw using ‡exists_tempo st.place
  let g : JumpContext S ☆X := ⟨s, v, w, st, hw⟩
  obtain ⟨t, ht, -⟩ := ‡common_tests g l (by transfer; exact hX)
  change TangentStage S ☆X s v t at ht
  have mem : ☆(X.X.H.eval s (a r)) ∈ S.K := by
    refine ht.listen.mem (‡(standard_fixed k)) ✧(a r) ?_ ?_
    · transfer
      exact hk
    · transfer
      rfl
  refine ⟨⟨_, mem⟩, rfl, fun p => ?_⟩
  change autApp p.aut ☆(X.X.H.eval s (a r)) = _
  have hop := st.jump p
  unfold RightJump at hop
  unfold autApp
  have eq := hj p
  transfer +merge [eq, hop]
  rw [hφ, RingHom.comp_apply, eq, ← EmbeddingReturn.via, RingHom.comp_apply,
    hop.1, hop.2.1]
  rfl

/-- The actual packet supplies the reference vector. Its single lift reads
the given chart tests at home and at every return of this same plan. -/
theorem Bare.packetReference (D : Bare R P ι)
    (d : Plan D.φ D.root.n D.root.shot D.root.flag)
    (hd : D.Exhibits d) (X : SystemData) (hX : X.X.Good)
    (a : R →+* X.X.H.A) (j : P → EmbeddingReturn X.X.H)
    (hφ : ∀ z, D.φ z = (X.X.H.eval (j z).y).comp a) :
    D.PacketReference d X a j := by
  intro T hT
  let gen (i : ι) := D.π (MvPolynomial.X i)
  have h := (Filter.eventually_all_finite (hT.union (Set.finite_range gen))).mpr
    fun r _ => reference_value X hX a j D.φ hφ r
  refine (h.and (D.lifts T hT)).mono ?_
  intro M ev _ _ _ S hp s v mark st hj
  choose x home pick using fun i => ev.1 (gen i) (Or.inr (Set.mem_range_self i)) mark st hj
  have twist := fun p i => pick i p
  obtain ⟨ψ, hψ, read, arrows⟩ := ev.2 hp mark x twist
  refine ⟨x, ψ, home, twist, hψ, ?_, read, arrows d hd⟩
  intro r hr
  obtain ⟨p⟩ := hp
  obtain ⟨y, hy, landing⟩ := ev.1 r (Or.inl hr) mark st hj
  rw [(S.twist p).injective ((read p r hr).trans (landing p).symm)]
  exact hy

omit [Tangent.Current] in
/-- Read one function on a principal refinement from the *base*
packet, even though the coordinate ring map goes from the base to
the refinement. The numerator and denominator use the same return. -/
theorem principal_value (X : SystemData) (hX : X.X.Good)
    {H : Hall} (f : Pass H X.X.H) (hf : f.Principal) (r : H.A) :
    ∀ᵂ M, ∀ [AutWorld M] {S : Transport.Scale} {s : Head ☆X} {v : S.Pick → Jump ☆X}
      (mark : S.Pick → ★(EmbeddingReturn H)), Availability.Stage S ☆X s v →
      (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) →
      ∃ y : S.K, ∀ p, S.twist p y = ☆(H.eval (⬡(mark p)).y r) := by
  obtain ⟨d, inlet⟩ := hf
  let := f.ψ.toAlgebra
  have := inlet.away
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj d r
  let b := d ^ n
  have hb : IsUnit (f.ψ b) := by
    rw [show b = d ^ n from rfl, map_pow]
    exact inlet.unit.pow _
  have eq : r * f.ψ b = f.ψ a := by
    rw [show b = d ^ n from rfl, map_pow]
    exact ha
  have land := reference_value X hX (RingHom.id X.X.H.A)
    (fun u : EmbeddingReturn H => u.pass f)
    (fun u => H.eval u.y |>.comp f.ψ) (fun u => (f.eval_lift u.y).symm)
  eventually M =>
  intro _ S s v mark st hj
  obtain ⟨x, -, hx⟩ := ‡(land a) mark st hj
  obtain ⟨z, -, hz⟩ := ‡(land b) mark st hj
  refine ⟨x / z, fun p => ?_⟩
  rw [map_div₀, hx p, hz p]
  transfer
  simp only [RingHom.comp_apply]
  rw [div_eq_iff (hb.map (H.eval _)).ne_zero, ← map_mul, eq]

/-- The actual coefficient lift over a principal open. All finite tests
and every arrow are read at the prescribed marks by one homomorphism. -/
theorem Bare.principal_values {H : Hall} (D : Bare H.A (EmbeddingReturn H) ι)
    (hφ : ∀ p, D.φ p = H.eval p.y)
    (X : SystemData) (hX : X.X.Good) (f : Pass H X.X.H) (hf : f.Principal)
    (T : Set H.A) (fin : T.Finite) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, Nonempty S.Pick →
      ∀ {s : Head ☆X} {v : S.Pick → Jump ☆X} (mark : S.Pick → ★(EmbeddingReturn H)),
      Availability.Stage S ☆X s v → (∀ p, ☆((⬡(mark p)).pass f = ⬡(v p))) →
      ∃ ψ : H.A →+* S.K, (∀ p, ∀ r ∈ T, S.twist p (ψ r) = ☆(H.eval (⬡(mark p)).y r)) ∧
        ∀ d : Plan D.φ D.root.n D.root.shot D.root.flag, D.Exhibits d →
          (Stage.mk ψ mark).entries d := by
  have gen := Filter.eventually_all.mpr fun i =>
    principal_value X hX f hf (D.π (MvPolynomial.X i))
  have same (r : H.A) : ∀ᵂ M, ∀ u : ★(EmbeddingReturn H), ☆(D.φ ⬡u r) = ☆(H.eval (⬡u).y r) := by
    eventually M =>
    intro u
    transfer
    rw [hφ]
  have sameG := Filter.eventually_all.mpr fun i => same (D.π (MvPolynomial.X i))
  have sameT := (Filter.eventually_all_finite fin).mpr fun r _ => same r
  have lifts := D.lifts T fin
  eventually M =>
  intro _ _ S hp s v mark st hj
  choose x hx using fun i => ‡gen i mark st hj
  obtain ⟨ψ, -, read, arrows⟩ :=
    ‡lifts hp mark x fun p i => (hx i p).trans (‡sameG i (mark p)).symm
  exact ⟨ψ, fun p r hr => (read p r hr).trans (‡sameT r hr (mark p)), arrows⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
