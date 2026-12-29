import SectionConjecture.LogBound.SeedEstimates.MovingDiagram

/-!
# Refinement of marked Laurent plans

For step 4 of #2721, trperiod 1129–1155. Each new marking is passed back
to the original base. Evaluate both formal transports through the same
ring map and keep the rational matrices and weight flags unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable {H J : Hall} {i j n : FI} {B : EmbeddingReturn H → PointComparison n}
    {F : ∀ (K : Type) [Field K], (H.A →+* K) → ModuleFlag K⸨X⸩ n}

/-- Pull back the regular entries, retaining the rational matrix. -/
def Arrow.pullMarked (a : Arrow H.A i j) (f : Pass J H) : Arrow J.A i j :=
  ⟨a.dr.map f.ψ, a.betti⟩

/-- Every marked square commutes after passing to the new base. -/
theorem Arrow.agrees.pullMarked {a : Arrow H.A i j}
    {X : EmbeddingReturn H → PointComparison i} {Y : EmbeddingReturn H → PointComparison j}
    (h : a.agrees (fun p : EmbeddingReturn H => H.eval p.y) X Y) (f : Pass J H) :
    (a.pullMarked f).agrees (fun p : EmbeddingReturn J => J.eval p.y)
      (fun p => X (p.pass f)) (fun p => Y (p.pass f)) := by
  intro p
  change (X (p.pass f)).Agree (Y (p.pass f)) a.betti ((a.dr.map f.ψ).map (J.eval p.y))
  rw [f.eval_matrix]
  exact h (p.pass f)

variable [Tangent.Current]

/-- Both arms of a pair use the same return and the same specialization. -/
def Seed.pullMarked (s : Seed H.A (EmbeddingReturn H) n B F) (f : Pass J H) :
    Seed J.A (EmbeddingReturn J) n (fun p => B (p.pass f))
      (fun K _ ψ => F K (ψ.comp f.ψ)) := by
  induction s with
  | pair n Y t W V =>
    exact .pair n Y (fun p : EmbeddingReturn J => t (p.pass f))
      (fun K _ ψ => W K (ψ.comp f.ψ)) (fun K _ ψ => V K (ψ.comp f.ψ))
  | unit => exact .unit
  | plus _ _ a b => exact .plus a b
  | tensor _ _ a b => exact .tensor a b
  | dual _ a => exact .dual a

/-- One occurrence on the refined base. -/
def Input.pullMarked (s : Input H.A (EmbeddingReturn H)) (f : Pass J H) :
    Input J.A (EmbeddingReturn J) :=
  ⟨s.n, fun p => s.shot (p.pass f), fun K _ ψ => s.flag K (ψ.comp f.ψ),
    s.seed.pullMarked f⟩


/-- Pull back an entire plan, keeping the exact root family at every field. -/
def Plan.pullMarked (d : Plan (fun p : EmbeddingReturn H => H.eval p.y) n B F) (f : Pass J H) :
    Plan (fun p : EmbeddingReturn J => J.eval p.y) n (fun p => B (p.pass f)) (fun K _ ψ => F K (ψ.comp f.ψ)) := by
  induction d with
  | fuel s => exact .fuel (s.pullMarked f)
  | plus _ _ a b => exact .plus a b
  | map _ u h e a => exact .map a (u.pullMarked f) (h.pullMarked f) e
  | comap _ u h e b => exact .comap b (u.pullMarked f) (h.pullMarked f) e

/-- Input order and multiplicity are preserved. -/
theorem Plan.inputs_pullMarked (d : Plan (fun p : EmbeddingReturn H => H.eval p.y) n B F) (f : Pass J H) :
    (d.pullMarked f).inputs = d.inputs.map (fun s => s.pullMarked f) := by
  induction d with
  | fuel => rfl
  | plus a b ha hb =>
    change (a.pullMarked f).inputs ++ (b.pullMarked f).inputs =
      (a.inputs ++ b.inputs).map _
    rw [ha, hb, List.map_append]
  | map _ _ _ _ h | comap _ _ _ _ h => exact h

/-- The list of arrows has the same postorder, as well as the same Betti matrices. -/
theorem Plan.arrows_pullMarked (d : Plan (fun p : EmbeddingReturn H => H.eval p.y) n B F) (f : Pass J H) :
    (d.pullMarked f).arrows =
      d.arrows.map (fun a => ⟨a.1, a.2.1, a.2.2.pullMarked f⟩) := by
  induction d with
  | fuel => rfl
  | plus a b ha hb =>
    change (a.pullMarked f).arrows ++ (b.pullMarked f).arrows =
      (a.arrows ++ b.arrows).map _
    rw [ha, hb, List.map_append]
  | map a u _ _ h | comap a u _ _ h =>
    change (a.pullMarked f).arrows ++ [⟨_, _, u.pullMarked f⟩] =
      (a.arrows ++ [(⟨_, _, u⟩ : Σ i j, Arrow H.A i j)]).map _
    rw [h, List.map_append]
    rfl

/-- The original rational weight at every vertex witnesses strictness
of the refined plan. -/
theorem Plan.Strict.pullMarked {d : Plan (fun p : EmbeddingReturn H => H.eval p.y) n B F} {W : ModuleFlag ℚ n}
    (h : d.Strict W) (f : Pass J H) : (d.pullMarked f).Strict W := by
  induction d with
  | fuel => exact fun p k => h (p.pass f) k
  | plus _ _ a b =>
    obtain ⟨hw, U, V, hu, hv, e⟩ := h
    exact ⟨fun p k => hw (p.pass f) k, U, V, a hu, b hv, e⟩
  | map _ _ _ _ a | comap _ _ _ _ a =>
    obtain ⟨hw, U, hu, e⟩ := h
    exact ⟨fun p k => hw (p.pass f) k, U, a hu, e⟩

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
