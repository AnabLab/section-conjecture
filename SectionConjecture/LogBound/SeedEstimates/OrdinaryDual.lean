import SectionConjecture.LogBound.SeedEstimates.OrdinaryModel
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.Basic.Specialization

/-!
# Duality for ordinary strict plans

Step 4 of #2721, trperiod 1129–1155. Dualize the seed at each fuel
occurrence, preserve the ordered sums and exchange images and inverse
images. The transposed matrices stay in their original postorder.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable {R P : Type} [CommRing R] {i j : FI} {φ : P → R →+* ℂ}
    {X : P → PointComparison i} {Y : P → PointComparison j}

/-- Transpose both matrices in the prescribed bases. -/
def Arrow.dual (f : Arrow R i j) : Arrow R j i := ⟨f.drᵀ, f.bettiᵀ⟩

theorem Arrow.agrees.dual {f : Arrow R i j} (h : f.agrees φ X Y) :
    f.dual.agrees φ (fun z => (Y z).dual) (fun z => (X z).dual) := by
  intro z
  refine ⟨(msq_dual (h z).P.symm).symm, (msq_dual (h z).tr.symm).symm, ?_, ?_⟩
  · apply isHom_of_intertwine
    intro t
    simp only [PointComparison.dual, MHS.dual_action]
    exact msq_dual ((h z).M.comm t)
  · simp only [Arrow.dual, PointComparison.dual, Matrix.mul_neg, Matrix.neg_mul,
      ← transpose_mul, (h z).N]

private theorem dual_sum (A : PointComparison i) (B : PointComparison j) :
    (A.sum B).dual = A.dual.sum B.dual := by
  apply PointComparison.ext
  · exact glDual_glSum _ _
  · apply MHS.action_injective
    apply MonoidHom.ext
    intro t
    simp only [PointComparison.dual, PointComparison.sum, MHS.dual_action, MHS.sum_action,
      glDual_glSum]
  · exact glDual_glSum _ _
  · ext (a | a) (b | b) <;> simp [PointComparison.dual, PointComparison.sum]

theorem WeightAt.dual {W : ModuleFlag ℚ i} (h : WeightAt X W) :
    WeightAt (fun z => (X z).dual) (dualF W) := by
  intro z k
  rw [scale_dual, dualF, h z (1 - k)]
  change _ = (X z).M.dual.W (-k)
  rw [MHS.dual_W]
  rw [show -(1 - k) = -1 - -k by omega]

variable [Tangent.Current]

/-- Duality is applied directly only at the fuel occurrences. -/
def Input.dual (s : Input R P) : Input R P :=
  ⟨s.n, fun z => (s.shot z).dual, fun L _ ψ => dualF (s.flag L ψ), s.seed.dual⟩

/-- Transport the two root indices without changing either occurrence list. -/
private theorem change_root {B : P → PointComparison i}
    {F G : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}
    {W : ModuleFlag ℚ i} {s : List (Input R P)} {l : List (Σ i j, Arrow R i j)}
    (e : Plan φ i X F) (hx : X = B) (hf : F = G)
    (hw : e.Strict W) (hs : e.inputs = s) (hl : e.arrows = l) :
    ∃ d : Plan φ i B G, d.Strict W ∧ d.inputs = s ∧ d.arrows = l := by
  subst B G
  exact ⟨e, hw, hs, hl⟩

/-- Duality for every specialization of the same strict plan. Every fuel
occurrence remains in place, and every arrow is reversed in place. -/
theorem Plan.Strict.dual
    {F : ∀ (L : Type) [Field L], (R →+* L) → ModuleFlag L⸨X⸩ i}
    {d : Plan φ i X F} {W : ModuleFlag ℚ i} (h : d.Strict W) :
    ∃ e : Plan φ i (fun z => (X z).dual) (fun L _ ψ => dualF (F L ψ)),
      e.Strict (dualF W) ∧ e.inputs = d.inputs.map Input.dual ∧
      e.arrows = d.arrows.map (fun ⟨a,b,f⟩ => ⟨b,a,f.dual⟩) := by
  induction d with
  | fuel s =>
    exact ⟨.fuel s.dual, WeightAt.dual h, rfl, rfl⟩
  | plus a b ha hb =>
    obtain ⟨hw, U, V, hu, hv, rfl⟩ := h
    obtain ⟨c, hc, cin, car⟩ := ha hu
    obtain ⟨d, hd, din, dar⟩ := hb hv
    refine change_root (c.plus d) ?_ ?_ ?_ ?_ ?_
    · funext z
      exact (dual_sum ..).symm
    · funext L _ ψ
      exact (dualF_plus ..).symm
    · refine ⟨?_, dualF U, dualF V, hc, hd, dualF_plus ..⟩
      simpa only [dual_sum] using hw.dual
    · change c.inputs ++ d.inputs = (a.inputs ++ b.inputs).map _
      rw [cin, din, List.map_append]
    · change c.arrows ++ d.arrows = (a.arrows ++ b.arrows).map _
      rw [car, dar, List.map_append]
  | map a f agree epi ha =>
    obtain ⟨hw, U, hu, rfl⟩ := h
    obtain ⟨b, hb, bin, bar⟩ := ha hu
    refine change_root (b.comap f.dual agree.dual (minj_transpose.mpr epi)) rfl ?_
      ⟨hw.dual, dualF U, hb, dualF_map ..⟩ bin ?_
    · funext L _ ψ
      exact (dualF_map ..).symm
    · change b.arrows ++ [⟨_, _, f.dual⟩] =
        (a.arrows ++ ([⟨_, _, f⟩] : List (Σ i j, Arrow R i j))).map _
      rw [bar, List.map_append]
      rfl
  | comap a f agree mono ha =>
    obtain ⟨hw, U, hu, rfl⟩ := h
    obtain ⟨b, hb, bin, bar⟩ := ha hu
    refine change_root (b.map f.dual agree.dual (msurj_transpose.mpr mono)) rfl ?_
      ⟨hw.dual, dualF U, hb, dualF_comap ..⟩ bin ?_
    · funext L _ ψ
      exact (dualF_comap ..).symm
    · change b.arrows ++ [⟨_, _, f.dual⟩] =
        (a.arrows ++ ([⟨_, _, f⟩] : List (Σ i j, Arrow R i j))).map _
      rw [bar, List.map_append]
      rfl

namespace Ordinary

/-- The dual field of `LaurentLaws` requires only preservation of
eligibility at the individual inputs. -/
theorem Realizes.dual {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} {ok : Inputs P}
    (closed : ∀ D s, ok D s → ok D s.dual)
    {I : Type} [DecidableEq I] [Fintype I] {X : Object P I} {F}
    (h : Realizes ok X F) : Realizes ok X.dual (dualF F) := by
  obtain ⟨g, D, a, Y, d, W, rfl, ht, hi⟩ := h
  obtain ⟨e, he, ein, _⟩ := ht.dual
  refine ⟨dualF_good g, D, a, fun L _ ψ => dualF (Y L ψ), ?_⟩
  have eq : (fun p : EmbeddingReturn D.1 => p.shot (X.dual.atDesk a)) =
      fun p => (p.shot (X.atDesk a)).dual := by
    funext p
    rw [X.atDesk_dual, p.shot_dual]
  rw [eq]
  refine ⟨e, dualF W, rfl, he, ?_⟩
  rw [ein]
  intro s hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
  exact closed D t (hi t ht)

end Ordinary

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree
