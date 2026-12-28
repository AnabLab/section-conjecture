import SectionConjecture.LogBound.SeedEstimates.GeometricCoordinates
import SectionConjecture.LogBound.SeedEstimates.GeometricLeaves
import OAI.AlgebraicGeometry.ZilberPink.Availability.LocalComparison
import OAI.NumberTheory.Transcendence.Groups.RSys.Monoidal

/-!
# Matching tensor and dual inputs in the ordered reference frames

For #2721, trperiod 1145–1151. Both coordinates of a tensor are taken
in their prescribed order, including when several factors agree.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries Kronecker

theorem Coordinates.prod (m n : FI) :
    ∀ᵂ M, ∀ [IndexWorld M] {I J : Type} [FrameIx I] [FrameIx J]
      (e : m.α ≃ I) (q : n.α ≃ J), Coordinates m e → Coordinates n q →
      Coordinates (FI.of (m.α × n.α)) (e.prodCongr q) := by
  have point (k : m.α × n.α) :
      ∀ᵂ M, ∀ (a b : Ix) (x : a.E) (y : b.E) (z : (a.prod b).E),
        ☆((⟨a, x⟩ : Σ j : FI, j.α) = ⟨m, k.1⟩) →
        ☆((⟨b, y⟩ : Σ j : FI, j.α) = ⟨n, k.2⟩) →
        ☆(z = (⬡x, ⬡y)) →
        ☆((⟨⬡(a.prod b), z⟩ : Σ j : FI, j.α) = ⟨FI.of (m.α × n.α), k⟩) := by
    eventually M =>
    intro a b x y z h j l
    transfer +merge [h,j,l]
    cases h
    cases j
    cases l
    rfl
  have all := Filter.eventually_all.mpr point
  eventually M =>
  intro _ I J _ _ e q he hq
  constructor
  · change Ix.prod (ixOf I) (ixOf J) = _
    rw [he.1,hq.1]
    unfold Ix.prod
    transfer
    rfl
  · rintro ⟨i,j⟩
    exact ‡all (i,j) _ _ _ _ _ (he.2 i) (hq.2 j) (toIx_prod I J (e i) (q j))

private theorem tensor_basis {K : Type} [Field K] {i j I J : Type}
    (e : i ≃ I) (f : j ≃ J) :
    basisMap K (e.prodCongr f) = basisMap K e ⊗ₖ basisMap K f :=
  (RSys.Pred.basisMap_kronecker (R := K) e f).symm

/-- Dualization commutes with reindexing a flag by the chosen basis. -/
theorem dual_basis {K : Type} [Field K] {i I : Type}
    [Fintype i] [Fintype I] (e : i ≃ I) (F : ModuleFlag K i) :
    dualF (F.map (basisMap K e)) = (dualF F).map (basisMap K e) := by
  rw [dualF_map]
  ext k v
  rw [ModuleFlag.mem_comap, basisMap_transpose_mulVec, ModuleFlag.mem_map]
  simp only [basisMap_mulVec_equiv]
  constructor
  · exact fun hv => ⟨_, hv, by ext; simp⟩
  · rintro ⟨w, hw, rfl⟩
    simpa [Function.comp_assoc] using hw

variable {R T : Type} [CommRing R] {m n : FI}

set_option maxHeartbeats 400000 in
theorem Stage.matches.tensor (A : T → PointComparison m) (B : T → PointComparison n)
    (F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m)
    (G : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      (u : Stage R T S) {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J] {X : ComparisonFamily S.diagram I}
      {Y : ComparisonFamily S.diagram J} {U V},
      u.matches m A F X U → u.matches n B G Y V →
      u.matches (FI.of (m.α × n.α)) (fun p => (A p).tensor (B p))
        (fun K _ ψ => (F K ψ).tensor (G K ψ)) (X.tensor Y) (U.tensor V) := by
  eventually M =>
  intro _ _ _ S u I J _ _ _ _ _ _ X Y U V a b
  have := ‡TwoAdic.event
  have := ‡localComparison S.twist
  obtain ⟨e,x,he,hx,rfl,rfl⟩ := a
  obtain ⟨f,y,hf,hy,rfl,rfl⟩ := b
  refine ⟨e.prodCongr f, fun p => ✧((⬡(x p)).tensor ⬡(y p)),
    ‡(Coordinates.prod m n) e f he hf, ?_, (LocalComparison.tensor I J x y).symm, ?_⟩
  · intro p
    transfer +merge [hx p, hy p]
    rename_i h k
    cases h
    cases k
    rfl
  · rw [tensor_basis, ModuleFlag.map_tensor]

set_option maxHeartbeats 400000 in
theorem Stage.matches.dual (B : T → PointComparison n)
    (F : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      (u : Stage R T S) {I : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      {X : ComparisonFamily S.diagram I} {U},
      u.matches n B F X U →
      u.matches n (fun p => (B p).dual) (fun K _ ψ => dualF (F K ψ)) X.dual (dualF U) := by
  eventually M =>
  intro _ _ _ S u I _ _ _ X U a
  have := ‡TwoAdic.event
  have := ‡localComparison S.twist
  obtain ⟨e,x,he,hx,rfl,rfl⟩ := a
  refine ⟨e, fun p => ✧((⬡(x p)).dual), he, ?_, (LocalComparison.dual I x).symm, dual_basis e _⟩
  intro p
  transfer +merge [hx p]
  rename_i h
  cases h
  rfl

set_option maxHeartbeats 400000 in
theorem Stage.matches.unit :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      (u : Stage R T S),
      u.matches (FI.of Unit) (fun _ => PointComparison.unit) (fun _ _ _ => ModuleFlag.jump 0)
        (ComparisonFamily.unit S.diagram) (ModuleFlag.jump 0) := by
  have coord : ∀ᵂ M, ∀ x : (Ix.unit).E,
      ☆((⟨⬡(Ix.unit), x⟩ : Σ k : FI, k.α) = ⟨FI.of Unit, ()⟩) := by
    eventually M =>
    intro x
    unfold Ix.unit at *
    transfer
    cases x
    rfl
  eventually M =>
  intro _ _ _ S u
  have := ‡TwoAdic.event
  have := ‡localComparison S.twist
  refine ⟨Equiv.refl Unit, fun _ => ✧PointComparison.unit, ⟨rfl, ?_⟩, ?_,
    LocalComparison.unit.symm, ?_⟩
  · intro i
    cases i
    exact ‡coord _
  · intro p
    transfer
    rfl
  · change _ = ModuleFlag.map (basisMap S.K⸨X⸩ (id : Unit → Unit)) _
    rw [basisMap_id, ModuleFlag.map_one_mat]

variable [Tangent.Current]

set_option maxHeartbeats 400000 in
/-- Both arms use the marked shot of one return in the given Betti basis. -/
theorem PairLift.matches (H : HodgeEstimate n) (j : T → EmbeddingReturn H.B.D)
    (W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] [IndexWorld M] {S : Transport.Scale}
      {u : Stage R T S} {i : Ix} [Finite i.E] {X : EstimateFamily i} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V),
      u.matches (FI.of (n.α × n.α)) (fun p => (H.shot (j p)).tensor (H.shot (j p)).dual)
        (fun K _ ψ => (W K ψ).F.tensor (dualF (V K ψ).F))
        ((X.snap S r.pick).tensor (X.snap S r.pick).dual) (r.first.F.tensor (dualF r.second.F)) := by
  let Y := fun p => H.shot (j p)
  let F := fun (K : Type) [Field K] (ψ : R →+* K) => (W K ψ).F
  let G := fun (K : Type) [Field K] (ψ : R →+* K) => (V K ψ).F
  let D := fun (K : Type) [Field K] (ψ : R →+* K) => dualF (G K ψ)
  eventually M =>
  intro _ _ _ S u i _ X measured r
  let x : S.Pick → internalDiagram i.E := fun p => ✧(X.shot ⬡(r.pick p))
  have marked : ∀ p, ☆((⟨⬡(ixOf i.E), ⬡(x p)⟩ : Σ k : FI, PointComparison k) =
      ⟨n, Y ⬡(u.mark p)⟩) := by
    intro p
    unfold x Y
    transfer +merge [r.marked p]
    assumption
  have a : u.matches n Y F (X.snap S r.pick) r.first.F :=
    ⟨r.e, x, r.ordered, marked, rfl, r.first_eq⟩
  have b : u.matches n Y G (X.snap S r.pick) r.second.F :=
    ⟨r.e, x, r.ordered, marked, rfl, r.second_eq⟩
  exact ‡(Stage.matches.tensor Y (fun p => (Y p).dual) F D) u a
    (‡(Stage.matches.dual Y G) u b)

end
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
