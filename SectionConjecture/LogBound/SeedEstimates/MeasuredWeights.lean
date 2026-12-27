import SectionConjecture.LogBound.SeedEstimates.FrameMove
import SectionConjecture.LogBound.SeedEstimates.OrderedMatch
import SectionConjecture.LogBound.SeedEstimates.OrderedStage
import SectionConjecture.LogBound.SeedEstimates.RequestFold
import SectionConjecture.LogBound.SeedEstimates.OrdinaryDual
import SectionConjecture.LogBound.SeedEstimates.TensorArrows
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.RealizationCost

/-!
# Rational weights at a measured reference return

For #2721, trperiod 1148–1155. The reference gauge is the one already
used by the pair, with its ordered coordinates. Only the reference pick
needs the return estimate.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries Kronecker

variable {R T : Type} [CommRing R] {n : FI}

/-- Externalization of a fixed rational filtration in an ordered basis. -/
def RationalFlags : Prop :=
  ∀ (m : FI) (W : ModuleFlag ℚ m), W.Good →
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] {I : Type} [FrameIx I] [Fintype I]
      (e : m.α ≃ I), Coordinates m e → ∀ G : iFlt ℂ I,
        ☆((⟨⬡(ixOf I), G⟩ : Σ k : FI, ModuleFlag ℂ k) =
          ⟨m, W.vecScale (Rat.castHom ℂ)⟩) →
          asFlt ℂ I G = (W.map (basisMap ℚ e)).vecScale (Rat.castHom (★ℂ))

variable [Tangent.Current]

private def atBase (H : HodgeEstimate n) : ModuleFlag ℚ n :=
  fun k => (H.c.fiber H.B.D.zero).rationalWeight (-k)

private theorem base_weight (H : HodgeEstimate n) :
    WeightAt (n := n) (fun j => H.shot j) (atBase (n := n) H) := by
  intro v k
  exact ((H.c.fiber H.B.D.zero).vecSpan_rationalWeight (-k)).trans
    (congrFun (H.c.panel.weight H.B.D.zero v.y) (-k))

private def shotW (x : Σ k : FI, PointComparison k) : Σ k : FI, ModuleFlag ℂ k :=
  ⟨x.1, fun t => x.2.M.W (-t)⟩

private theorem shotW_eq (H : HodgeEstimate n) (p : EmbeddingReturn H.B.D) :
    shotW ⟨n, H.shot p⟩ = ⟨n, (atBase (n := n) H).vecScale (Rat.castHom ℂ)⟩ :=
  congrArg (Sigma.mk n) (funext (base_weight (n := n) H p)).symm

private theorem shotW_left {i : FI} (X : HodgeEstimate i) (a : EmbeddingReturn X.B.D) :
    (⟨i, X.weight a.y⟩ : Σ k : FI, ModuleFlag ℂ k) = shotW ⟨i, X.shot a⟩ := rfl

private theorem ordinary_weight {i : FI} (X : HodgeEstimate i) (a : EmbeddingReturn X.B.D)
    (H : HodgeEstimate n) (p : EmbeddingReturn H.B.D)
    (h : (⟨i, X.shot a⟩ : Σ k : FI, PointComparison k) = ⟨n, H.shot p⟩) :
    (⟨i, X.weight a.y⟩ : Σ k : FI, ModuleFlag ℂ k) =
      ⟨n, (atBase (n := n) H).vecScale (Rat.castHom ℂ)⟩ :=
  (shotW_left (i := i) X a).trans ((congrArg shotW h).trans (shotW_eq (n := n) H p))

private theorem marked_weight (H : HodgeEstimate n) (j : T → EmbeddingReturn H.B.D) :
    ∀ᵂ M, ∀ [IndexWorld M] (i : Ix) (X : EstimateFamily i)
      (a : X.Step) (p : ★T) (G : iFlt ℂ i.E),
      ☆((⟨i, X.shot ⬡a⟩ : Σ k : FI, PointComparison k) = ⟨n, H.shot (j ⬡p)⟩) →
      ☆(⬡G = X.weight (⬡a).y) →
        ☆((⟨⬡(ixOf i.E), G⟩ : Σ k : FI, ModuleFlag ℂ k) =
          ⟨n, (atBase (n := n) H).vecScale (Rat.castHom ℂ)⟩) := by
  eventually M =>
  intro _ i X a p G ha hG
  transfer +merge [ha, hG]
  exact (congrArg (Sigma.mk i) hG).trans (ordinary_weight (i := i) (n := n) X a H (j p) ha)

private theorem landing_weight :
    ∀ᵂ M, ∀ [IndexWorld M] (i : Ix) (X : EstimateFamily i) (a : X.Step),
      ∃ G : iFlt ℂ i.E, asFlt ℂ i.E G = X.weight (X.landing a) ∧ ☆(⬡G = X.weight (⬡a).y) := by
  eventually M =>
  intro _ i X a
  obtain ⟨G, hG⟩ : ∃ G : iFlt ℂ i.E, ☆(⬡G = X.weight (⬡a).y) := by
    transfer +merge
    exact ⟨_, rfl⟩
  refine ⟨G, ?_, hG⟩
  unfold EstimateFamily.weight
  congr 1
  transfer +merge [hG]
  exact hG

/-- The sharp gauge identifies the chosen weight, in the same coordinates
as the marked comparison used by both arms of the detector. -/
private theorem PairLift.picked_weight (flag : RationalFlags) (H : HodgeEstimate n)
    (j : T → EmbeddingReturn H.B.D)
    (W V : ∀ (K : Type) [Field K], (R →+* K) → FormalTransport K n) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
      {u : Stage R T S} {i : Ix} [Finite i.E] {X : EstimateFamily i} {measured : Set S.Pick}
      (r : PairLift u measured X H j W V), DiscChoices S → ∀ t : S.Pick,
      t ∈ measured →
        let F := (atBase (n := n) H).map (basisMap ℚ r.e)
        Matches S.dust (rootK S.k) (F.tensor (dualF F)) (X.duo S r.pick t) := by
  have fixed := flag n _ ((base_weight (n := n) H).good (Classical.arbitrary _))
  eventually M =>
  intro _ _ _ _ S u i _ X measured r a t ht
  obtain ⟨G, hg, hG⟩ := ‡landing_weight i X (r.pick t)
  have he := ‡(marked_weight (n := n) H j) i X (r.pick t) (u.mark t) G (r.marked t) hG
  obtain ⟨F, _, hF, hm⟩ := (a.perform r.cert).sharp r.sharp
  have eq : F = (atBase (n := n) H).map (basisMap ℚ r.e) := by
    apply ModuleFlag.scale_injective (Rat.castHom (★ℂ))
    exact ((hF _).trans hg.symm).trans (‡fixed r.e r.ordered G he)
  subst F
  exact hm t (r.low t ht)


namespace Ordinary

universe z v

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {d E : Subtype P} {N : Generators d} {B : Tests N}
    {s t : Input E.1.A (EmbeddingReturn E.1)}

private def ReferenceWeight [M : World] [Arith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {Ctr : Type z} {L : Ctr → Type v}
    (i : FI) (Y : EmbeddingReturn E.1 → PointComparison i)
    (l : LeafData S Ctr L) (p : S.Pick) : Prop :=
  ∃ W : ModuleFlag ℚ i, WeightAt Y W ∧ ∃ e : i.α ≃ l.ν.J,
    Coordinates i e ∧ Matches S.dust (rootK S.k) (W.map (basisMap ℚ e)) (l.ν.E p)

private def Requests.Weighted (q : Requests.{z,v} B E s) : Prop :=
  ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
    {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
    {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
    (a : ∀ j, (q.ask j).Data u measured pk L), S.Good → DiscChoices S →
      ∀ p ∈ measured, ReferenceWeight (E := E) s.n s.shot (q.run a) p

omit [Tangent.Current] in
private theorem dual_reindex {i I : Type} [Fintype i] [Fintype I]
    (e : i ≃ I) (F : ModuleFlag ℚ i) :
    (dualF F).map (basisMap ℚ e) = dualF (F.map (basisMap ℚ e)) := by
  rw [dualF_map]
  ext k v
  rw [ModuleFlag.mem_comap, basisMap_transpose_mulVec, ModuleFlag.mem_map]
  simp only [basisMap_mulVec_equiv]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [Function.comp_assoc] using hw
  · exact fun hv => ⟨_, hv, by ext; simp⟩

omit [Tangent.Current] in
private theorem tensor_basis {i j I J : Type} (e : i ≃ I) (f : j ≃ J) :
    basisMap ℚ (e.prodCongr f) = basisMap ℚ e ⊗ₖ basisMap ℚ f :=
  (RSys.Pred.basisMap_kronecker (R := ℚ) e f).symm

private theorem Requests.Weighted.dual {q : Requests.{z,v} B E s}
    (a : q.Weighted) : q.dual.Weighted := by
  unfold Weighted at *
  eventually M =>
  intro _ _ _ _ S u measured Ctr pk L data good disc p hp
  obtain ⟨W, hw, e, he, h⟩ := ‡a data good disc p hp
  refine ⟨dualF W, hw.dual, e, he, ?_⟩
  erw [dual_reindex e W]
  exact h.dual

private theorem Requests.Weighted.tensor {q : Requests.{z,v} B E s}
    {r : Requests.{z,v} B E t} (a : q.Weighted) (b : r.Weighted) : (q.tensor r).Weighted := by
  unfold Weighted at *
  eventually M =>
  intro _ _ _ _ S u measured Ctr pk L data good disc p hp
  have : Giant S.k := ⟨good.k⟩
  obtain ⟨W, hw, e, he, l⟩ := ‡a (fun j => data (.inl j)) good disc p hp
  obtain ⟨V, hv, f, hf, r⟩ := ‡b (fun j => data (.inr j)) good disc p hp
  refine ⟨W.tensor V, hw.tensor hv, e.prodCongr f, ‡(Coordinates.prod s.n t.n) e f he hf, ?_⟩
  erw [tensor_basis e f, ModuleFlag.map_tensor]
  exact l.tens r

private theorem Requests.unit_weight : (Requests.unit.{z,v} B E).Weighted := by
  unfold Weighted
  eventually M =>
  intro _ _ _ _ S u measured Ctr pk L data good disc p hp
  have : Giant S.k := ⟨good.k⟩
  obtain ⟨e, _, he, _⟩ := ‡(Stage.matches.unit (R := E.1.A) (T := EmbeddingReturn E.1)) u
  refine ⟨ModuleFlag.jump 0, ?_, e, he, ?_⟩
  · intro a k
    rw [scale_jump]
    change (ModuleFlag.jump 0 : ModuleFlag ℂ Unit) k = (MHS.step Unit 0).W (-k)
    simp [ModuleFlag.jump, MHS.step, stepW]
  · have eq : e = Equiv.refl Unit := Subsingleton.elim _ _
    subst e
    change Matches S.dust (rootK S.k)
      (ModuleFlag.map (basisMap ℚ (id : Unit → Unit)) (ModuleFlag.jump 0)) 1
    rw [basisMap_id, ModuleFlag.map_one_mat]
    exact matches_zero _

private theorem Requests.pair_weight (flag : RationalFlags) (q : PairRequest B E) :
    (Requests.pair.{z,v} q).Weighted := by
  unfold Weighted
  eventually M =>
  intro _ _ _ _ S u measured Ctr pk L data good disc p hp
  let z₀ : q.Data u measured pk L := data ()
  let e := z₀.lift.e
  have h := ‡(PairLift.picked_weight (R := E.1.A) (n := q.n)
    flag q.Y q.mark q.active q.idle) z₀.lift disc p hp
  have hw : WeightAt (n := q.n) (fun p => q.Y.shot (q.mark p)) (atBase (n := q.n) q.Y) :=
    fun v => base_weight (n := q.n) q.Y (q.mark v)
  change ReferenceWeight (E := E) q.input.n q.input.shot z₀.leaf p
  rw [q.input_eq]
  refine ⟨_, hw.tensor hw.dual, e.prodCongr e,
    ‡(Coordinates.prod q.n q.n) e e z₀.lift.ordered z₀.lift.ordered, ?_⟩
  erw [tensor_basis e e, ModuleFlag.map_tensor, dual_reindex e]
  exact h


/-- At a measured reference pick, each requested leaf matches the
ordinary weight in the given coordinate order. -/
theorem Requests.reference_weights (flag : RationalFlags)
    {i : FI} {Y : EmbeddingReturn E.1 → PointComparison i}
    {F : ∀ (A : Type) [Field A], (E.1.A →+* A) → ModuleFlag A⸨X⸩ i}
    (p : Plan (Plan.evaluations E.1) i Y F)
    (h : ∀ u ∈ p.inputs, admissible d B.selection E u) :
    let q := requests.{z,v} p h
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [BandRules M] [AutWorld M]
      {S : Transport.Scale} {u : Stage E.1.A (EmbeddingReturn E.1) S}
      {measured : Set S.Pick} {Ctr : Type z} {pk : Ctr → S.Pick} {L : Ctr → Type v}
      (a : ∀ x j, ((q x).ask j).Data u measured pk L), S.Good → DiscChoices S →
      ∀ t ∈ measured, let ref := fun x => (q x).run (a x)
      ∀ x (W : ModuleFlag ℚ (p.tree.input x).2.n), WeightAt (p.tree.input x).2.shot W →
        ∀ e : (p.tree.input x).2.n.α ≃ (ref x).ν.J, Coordinates (p.tree.input x).2.n e →
          Matches S.dust (rootK S.k) (W.map (basisMap ℚ e)) ((ref x).ν.E t) := by
  intro q
  have each (x) : (q x).Weighted :=
    Requests.induct_code (B := B) (fun _ (r : Requests.{z,v} B E _) => r.Weighted)
      (pair_weight flag) unit_weight (fun _ _ ih => ih.dual)
      (fun _ _ _ _ ia ib => ia.tensor ib) p h x
  unfold Weighted at each
  have hw := Filter.eventually_all.mpr each
  have uniq := Filter.eventually_all.mpr fun x => Coordinates.unique (p.tree.input x).2.n
  eventually M =>
  intro _ _ _ _ S u measured Ctr pk L a good disc t ht ref x W hW e he
  obtain ⟨V, hV, f, hf, matchV⟩ := ‡hw x (a x) good disc t ht
  have eq : V = W := by
    apply ModuleFlag.scale_injective (Rat.castHom ℂ)
    let y : EmbeddingReturn E.1 := Classical.arbitrary _
    exact funext fun j => (hV y j).trans (hW y j).symm
  obtain rfl := ‡uniq x hf he
  exact eq ▸ matchV

end Ordinary

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
