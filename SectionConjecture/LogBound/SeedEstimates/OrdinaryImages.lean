import SectionConjecture.LogBound.SeedEstimates.RealizesOn
import SectionConjecture.LogBound.SeedEstimates.PanelArrows
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# Images and inverse images of ordinary Laurent realizations

Step 4 of #2721, trperiod 1129–1155. Work first on a fixed common desk,
using the panel map there for both its rational matrix and its de Rham
matrix. The new vertex adds no fuel. The directed family lets us refine
the witnesses of the original realization and the map simultaneously.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport Function Filter
open scoped LaurentSeries

variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]

private theorem plain_map {H : Hall} {A : Panel 2 H I} {B : Panel 2 H J} (u : A.Map B) :
    (LogPanel.plain A).LogPanelMap (.plain B) u.β u.dR := by
  refine ⟨⟨u, rfl, rfl⟩, ?_⟩
  change u.β * 0 = 0 * u.β
  rw [Matrix.mul_zero, Matrix.zero_mul]

variable [Tangent.Current] {K : IntermediateField ℚ ℂ} {P : Desk K → Prop}
    {ok : Inputs P} {X : Object P I} {Y : Object P J} {D : Subtype P}
    {M : Matrix J I K} {F : ModuleFlag K⸨X⸩ I} {G : ModuleFlag K⸨X⸩ J}

private theorem root_weight {A T : Type} [CommRing A] {φ : T → A →+* ℂ} {n : FI}
    {B : T → PointComparison n} {Z : ∀ (L : Type) [Field L], (A →+* L) → ModuleFlag L⸨X⸩ n}
    {d : Plan φ n B Z} {W : ModuleFlag ℚ n} (h : d.Strict W) : WeightAt B W := by
  cases d with
  | fuel => exact h
  | plus | map | comap => exact h.1

/-- Append the image arrow on the same desk. The prescribed generic matrix
is the specialization of the very arrow used at this vertex. -/
theorem RealizesOn.map (h : RealizesOn ok X F D) (a : X.MapOn Y M D)
    (e : Surjective M.mulVec) : RealizesOn ok Y (F.map (castL M)) D := by
  obtain ⟨i, j, u, eq⟩ := a
  obtain ⟨good, _, Z, d, W, hz, hd, hs⟩ := h
  let b : Arrow D.1.A (FI.of I) (FI.of J) := ⟨u.dR, u.β⟩
  have agree : b.agrees (fun p : EmbeddingReturn D.1 => D.1.eval p.y)
      (fun p => p.shot (X.atDesk i)) (fun p => p.shot (Y.atDesk j)) :=
    Arrow.OverAgrees (i := FI.of I) (j := FI.of J)
      (U := .plain (X.atDesk i)) (V := .plain (Y.atDesk j))
      (φ := fun p : EmbeddingReturn D.1 => D.1.eval p.y) b (RingHom.id _) id
      (plain_map u) (fun _ => rfl)
  have rank : Surjective (u.dR.map D.1.val).mulVec := by rwa [eq]
  obtain ⟨onto, hw⟩ := Arrow.StrictEpi (i := FI.of I) (j := FI.of J)
    (U := .plain (X.atDesk i)) (V := .plain (Y.atDesk j))
    b D.1.val id W (plain_map u) rank (root_weight hd)
  refine ⟨good.map ((surjective_mulVec_map_iff ..).mpr e), j, _, d.map b agree onto,
    W.map u.β, ?_, ⟨hw, W, hd, rfl⟩, hs⟩
  change (Z K D.1.val).map (castL (u.dR.map D.1.val)) = _
  rw [hz, eq]

/-- Append the inverse-image arrow on the same desk with the inherited
rational weight filtration. -/
theorem RealizesOn.comap (h : RealizesOn ok Y G D) (a : X.MapOn Y M D)
    (e : Injective M.mulVec) : RealizesOn ok X (G.comap (castL M)) D := by
  obtain ⟨i, j, u, eq⟩ := a
  obtain ⟨good, _, Z, d, W, hz, hd, hs⟩ := h
  let b : Arrow D.1.A (FI.of I) (FI.of J) := ⟨u.dR, u.β⟩
  have agree : b.agrees (fun p : EmbeddingReturn D.1 => D.1.eval p.y)
      (fun p => p.shot (X.atDesk i)) (fun p => p.shot (Y.atDesk j)) :=
    Arrow.OverAgrees (i := FI.of I) (j := FI.of J)
      (U := .plain (X.atDesk i)) (V := .plain (Y.atDesk j))
      (φ := fun p : EmbeddingReturn D.1 => D.1.eval p.y) b (RingHom.id _) id
      (plain_map u) (fun _ => rfl)
  have rank : Injective (u.dR.map D.1.val).mulVec := by rwa [eq]
  obtain ⟨inj, hw⟩ := Arrow.StrictMono (i := FI.of I) (j := FI.of J)
    (U := .plain (X.atDesk i)) (V := .plain (Y.atDesk j))
    b D.1.val id W (plain_map u) rank (root_weight hd)
  refine ⟨good.comap ((injective_mulVec_map_iff ..).mpr e), i, _, d.comap b agree inj,
    W.comap u.β, ?_, ⟨hw, W, hd, rfl⟩, hs⟩
  change (Z K D.1.val).comap (castL (u.dR.map D.1.val)) = _
  rw [hz, eq]

variable [IsDirectedOrder (Subtype P)]

theorem Realizes.map (h : Realizes ok X F) (stable : ok.Stable) (a : X.Map Y M)
    (e : Surjective M.mulVec) : Realizes ok Y (F.map (castL M)) := by
  apply realizes_of_eventually
  filter_upwards [h.eventually stable, a.eventually] with D hd ad
  exact hd.map ad e

theorem Realizes.comap (h : Realizes ok Y G) (stable : ok.Stable) (a : X.Map Y M)
    (e : Injective M.mulVec) : Realizes ok X (G.comap (castL M)) := by
  apply realizes_of_eventually
  filter_upwards [h.eventually stable, a.eventually] with D hd ad
  exact hd.comap ad e

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary
