import SectionConjecture.LogBound.TapWindows.Selection
import SectionConjecture.LogBound.TapPrices.Realize
import SectionConjecture.LogBound.SmallSpaces.Reindex

/-!
# Reindex a centered tapped lattice from equality tests

Section 21 and Lemma 22.1. Reorder the ports by changing
the names of the rows. Equal tests at each temperature suffice
and give the required normalization on the new register.
-/

namespace SectionConjecture.LogBound.TapWindows

noncomputable section
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open Matrix Filter Schanuel.ShiftedLattice
open scoped Classical Kronecker ValuedScan
open Schanuel.Window WireTensor
open ValuedScan (cutAt scan)

variable [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι}
    {R S X : Reg ι} {d : Bulk ι}


open TapTemplates

omit [HasFullValueGroup] in
/-- The empty set of conditioning rows stays empty under a
change of output alphabet. -/
theorem rows {U V : Type} (p : Gen U) (e : U ≃ V) :
    p.pp.reindex e = (p.rows e.symm e.symm.injective).pp := by
  have h : (Equiv.emptySum Empty U) ∘
      ((Equiv.refl Empty).sumCongr e.symm) =
      e.symm ∘ Equiv.emptySum Empty V := by
    funext x
    cases x with
    | inl y => exact isEmptyElim y
    | inr y => rfl
  dsimp only [PP.reindex, Gen.pp, Gen.rows]
  congr 2
  rw [submatrix_submatrix, submatrix_submatrix, h]

variable (e : ∀ i, R i ≃ S i)
    {F : ValuedPresentation W R.bulk R} {G : ValuedPresentation W S.bulk S}
    {T : ∀ i, Tests (R i)}

/-- Reindex a presentation represented by tests. The normalizing
bulk is still the one of the original presentation. -/
theorem reindex_test (h : Represents F T) :
    Represents (F.reindex S.toFrame e) (fun i a x y =>
      T i a ((e i).symm x) ((e i).symm y)) := by
  intro i
  obtain ⟨g, hg, hT⟩ := h i
  rw [ValuedPresentation.reindex_pp, hg, rows]
  exact ⟨_, rfl, hT.rows (e i).symm⟩

section
variable [ValuedLatticeLaws]

/-- After normalization of bulk the actual uncentered lattices
are equal. -/
theorem named (h : Represents F T)
    (k : Represents G (fun i a x y => T i a ((e i).symm x) ((e i).symm y)))
    (d : W.Fits R.bulk S.bulk) :
    (F.lat.reindex S.toFrame e).rescale d = G.lat := by
  rw [← ValuedPresentation.reindex_lat, ← ValuedPresentation.rescale_lat]
  apply Represents.same _ k
  exact reindex_test e h

/-- Reindexing preserves centering. The ambient register type
and hence the displayed bulk may change. -/
theorem normalize (x : ValuedRegisterLattice W R) (d : W.Fits R.bulk S.bulk) :
    ((ValuedCenter.center x).reindex S.toFrame e).rescale d =
      ValuedCenter.center ((x.reindex S.toFrame e).rescale d) := by
  have z : vol (((ValuedCenter.center x).reindex S.toFrame e).rescale d) = 0 := by
    have h : vol ((ValuedCenter.center x).reindex S.toFrame e) =
        algebraMap ℝ (RealGerm W.U) 0 := by
      rw [ValuedLattice.vol_reindex, ValuedCenter.zero, map_zero]
    simpa only [zero_mul, map_zero] using ValuedLattice.vol_rescale d h
  have h : ((ValuedCenter.center x).reindex S.toFrame e).rescale d =
      ValuedCenter.move ((x.reindex S.toFrame e).rescale d)
        (ValuedCenter.correction x.rep) := by
    rw [ValuedLattice.reindex, ValuedCenter.center, ValuedCenter.push, ValuedCenter.move,
      ValuedLattice.rescale_push]
    rfl
  rw [h] at z ⊢
  exact ValuedCenter.eq_center _ z

end

open PeriodBounds Schanuel.Circuit SmallSpaces

section
variable [OperatorBounds] {β : ChargeScale ι} (a : ι → Side)
    (p : ∀ i, NonarchimedeanPrice ℂ (β.t i))
local notation "V" => β.envₚ a p

/-- The actual isometry of the small spaces carries the measured
point to the prescribed centered reference. -/
theorem measured {F : ValuedPresentation V R.bulk R} {G : ValuedPresentation V S.bulk S}
    (h : Represents F T)
    (k : Represents G (fun i t x y => T i t ((e i).symm x) ((e i).symm y)))
    (x : ValuedOriginComponent V R) (hx : x.val = ValuedCenter.center F.lat) :
    (reindex a p R S e x).val = ValuedCenter.center G.lat := by
  rw [val_reindex, hx]
  unfold Twist.move
  dsimp only [AmbientLattice.rescale, AmbientLattice.push, PriceSystem.split, ValuedScale.split]
  erw [← ValuedLattice.rescale_push]
  exact (normalize e F.lat _).trans (congrArg ValuedCenter.center (named e h k _))

end

end
end SectionConjecture.LogBound.TapWindows
