import OAI.AlgebraicGeometry.ZilberPink.Availability.Refinement
import OAI.AlgebraicGeometry.ZilberPink.MumfordTate.ClosureField
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.Linear.Index
import OAI.AlgebraicGeometry.ZilberPink.Nonstandard.BoundedCost

/-!
# A reference stage at a fixed algebraic mark

For #2721 and #3672. Use the singleton inclusion of a number field containing
all coordinates of an ordinary sector mark. Every pick of the refined packet
then has the prescribed home and landing. The automorphisms need not act
trivially outside the field. The displaced discs have separate markings.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.FixedHome

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard Transport MumfordTate
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems HodgeBounds

variable (D : IntermediateField ℚ ℂ) [FiniteDimensional ℚ D]

private def book : Leaf Unit where
  D := D
  P _ := {D.val.toRingHom}
  δ := 1 / (Module.finrank ℚ D : ℝ)
  pos := by
    have := Module.finrank_pos (R := ℚ) (M := D)
    positivity
  mass _ := by simp

private theorem fixes {i : Unit} (p : Pick (book D) i) (z : ℂ) (hz : z ∈ D) :
    p.aut z = z :=
  DFunLike.congr_fun (Set.mem_singleton_iff.mp p.has) ⟨z, hz⟩

variable (Z : SystemData) (s : Z.X.H.Mark) (hs : ∀ a, Z.X.H.loc s a ∈ D)

private def step (hs : ∀ a, Z.X.H.loc s a ∈ D) (i : Unit) (p : Pick (book D) i) :
    EmbeddingReturn Z.X.H :=
  ⟨s, s, p.aut.toRingHom, RingHom.ext fun a => fixes D p _ (hs a)⟩

/-- The refinement preserves both ends of every jump and the desired
parameters. The mass loss of fixing a finite extension is constant. -/
theorem stage (hs : ∀ a, Z.X.H.loc s a ∈ D)
    (hE : Z.X.H.E ≤ D) (hi : Complex.I ∈ D) (here : Z.X.Here s) :
    ∀ᵂ M, ∀ [AutWorld M] [IndexWorld M] {k α b₀ b₁ C : ★ℝ},
      IntervalOK k α b₀ b₁ → Limited C → 1 ≤ C →
      ∃ (S : Scale) (v : S.Pick → Jump ☆Z),
        S.k = k ∧ S.b₀ = b₀ ∧ S.b₁ = b₁ ∧ S.C = C ∧ Stage S ☆Z ✧s v ∧
        (∀ p, ☆((⬡(v p)).y = s)) ∧ ∀ p, LowJump ☆Z S.k (v p) := by
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun i => (book D).δ⁻¹ * Arith.height (Z.X.place s i))).bddAbove
  have bound (i) : (book D).δ⁻¹ * Arith.height (Z.X.place s i) ≤ B :=
    hB (Set.mem_range_self i)
  let packetNonempty (I : FI) : Nonempty (Leaf I.α) := ⟨⟨D, fun _ => {D.val.toRingHom}, _, (book D).pos, fun _ => (book D).mass ()⟩⟩
  eventually M =>
  intro _ _ k α b₀ b₁ C ok lc hc
  let L : PacketBook Ix.unit := ✧(book D)
  have : Nonempty Ix.unit.E := ⟨toIx Unit ()⟩
  let x : Ix.E ☆Z.i → ★ℂ := fun a => ☆(Z.X.place s a)
  let P := Set.range x
  have : Finite (Ix.E ☆Z.i) := ‡(Ix.finite_fixed Z.i)
  have fin : P.Finite := Set.finite_range _
  have bnd : FieldBounds L k 0 P := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [L]
      transfer
      exact fun _ p => fixes D p _ hi
    · apply ((‡(limited_fixed ((book D).δ⁻¹))).subpower ok.k).cost.of_le
      dsimp only [L]
      transfer
      exact le_rfl
    · rintro _ ⟨a,rfl⟩
      refine ⟨?_, ((‡(limited_fixed B)).subpower ok.k).cost.of_le ?_⟩
      · dsimp only [x]
        transfer
        exact mem_algebraicClosure_iff.mpr
          ((Algebra.IsAlgebraic.isAlgebraic (⟨_, hs (Z.X.coord a)⟩ : D)).algHom D.val)
      · dsimp only [x, L]
        transfer
        exact bound a
  have pick (i) (p : CardAt L i) :
      ∃ u : Jump ☆Z, RightJump ☆Z ✧s (cardAut p) u ∧ ☆(u.y = s) := by
    unfold RightJump
    dsimp only [L] at p ⊢
    transfer
    exact ⟨step D Z s hs i p, ⟨rfl, rfl, here⟩, rfl⟩
  choose j jump land using pick
  have call : Call ☆Z Ix.unit L k α b₀ b₁ (vault P) ✧s j := by
    refine ⟨ok, ‡ledger_ok ok.k bnd ok.α_lim ok.α_pos, vault_closed P, vault_trdeg fin, ?_, ?_, ?_⟩
    · intro a
      obtain ⟨i,eq⟩ : ∃ i : Ix.E ☆Z.i, x i = ☆((⬡(tplace ☆Z ✧s)) a) := by
        dsimp only [x]
        transfer
        exact ⟨a, rfl⟩
      refine ⟨⟨x i, vault_mem (Set.mem_range_self i)⟩, ?_⟩
      change x i = _
      transfer [eq]
      exact eq
    · dsimp only [L]
      transfer
      exact ⟨hE, fun _ p z => fixes D p _ (hE z.property)⟩
    · exact jump
  obtain ⟨T, a, γ, r, _, st⟩ := ‡Availability.stage call lc hc
  refine ⟨_, _, rfl, rfl, rfl, rfl, st, ?_, ?_⟩
  · exact fun p => land _ (r p)
  · intro p
    have h := land _ (r p)
    apply ((‡(limited_fixed (Real.log (2 + ‖Z.X.place s‖)))).subpower ok.k).of_le
    transfer [h]
    exact le_of_eq (by rw [h])

end SectionConjecture.LogBound.SeedCategory.FixedHome
