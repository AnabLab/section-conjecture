import SectionConjecture.LogBound.TapWindows.Rename
import SectionConjecture.LogBound.Taps.Family

/-!
# The partitions on a repeated reference

The reference side of Lemma 22.1. Retain the full label at
zero, regardless of coincident sites. The other tests use
only the specified partitions on the active factor.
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


open TapTemplates Taps

/-- All partition equalities at a site. -/
def tests {U : Type} (F : Flag U) (t : ℝ) (x y : U) : Prop :=
  ∀ j, t = F.site j → F.π j x = F.π j y

/-- Read the mode labels only at zero. -/
def tested {U Z : Type} (F : Flag U) : Tests (U × Z) :=
  fun t x y => (t = 0 → x = y) ∧ tests F t x.1 y.1

omit [HasFullValueGroup] in
/-- At zero the whole output already determines the base label. -/
theorem probe_tests {U Z : Type} [Fintype U] [Nonempty U] [Fintype Z] [Nonempty Z]
    (F : Flag U) (h : F.base = 0) :
    Reads (Taps.gen (F.label Z)) (tested F) := by
  refine ⟨fun x => (x, F.label Z x), rfl, ?_⟩
  intro t x y
  change ((t = 0 → x = y) ∧ (t = F.base → x.1 = y.1) ∧ tests F t x.1 y.1) ↔ _
  rw [h]
  exact ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, fun e => congrArg Prod.fst (k.1 e), k.2⟩⟩

/-- Use the literal generator underlying the taps, with the two
terminal registers represented by Z. -/
def point (F : Family W X) (Z : Reg ι) : Source W (X.prod Z) where
  g i := Taps.gen ((F.flag i).label (Z i))
  rad := (F.tapped Z).rad

omit [HasFullValueGroup] in
/-- The passive frequency factor adds only the test at zero. -/
theorem idle {U : Type} [Fintype U] [Nonempty U] :
    Reads (Gen.wire 0 U) (fun t x y => t = 0 → x = y) := by
  refine ⟨id, ?_, fun _ _ _ => Iff.rfl⟩
  rw [Gen.wire_mat]
  ext x y
  simp [one_apply, probe_apply]

variable {Z : Reg ι} {F : Family W X} {G : Family W R}
    {Y : Reg ι} (e : ∀ i, (R.prod Y) i ≃ (S.prod (X.prod Z)) i)

/-- The unpermuted tapped presentation. -/
theorem labels (h : ∀ i, (F.flag i).base = 0) :
    Represents (F.tapped Z) (fun i => tested (F.flag i)) :=
  fun i => ⟨_, rfl, probe_tests _ (h i)⟩

/-- The same site tests specify the repeated input, even if
the two quotient alphabets differ. -/
theorem repeated (h : ∀ i, (F.flag i).base = 0)
    (he : ∀ i t (x y : (S.prod (X.prod Z)) i),
      tests (F.flag i) t x.2.1 y.2.1 ↔
        tests (G.flag i) t ((e i).symm x).1 ((e i).symm y).1) :
    Represents (array S (point F Z)).rep (fun i t x y =>
      tested (G.flag i) t ((e i).symm x) ((e i).symm y)) := by
  intro i
  refine ⟨_, rfl, ?_⟩
  have r := (idle (U := S i)).prod (probe_tests (Z := Z i) _ (h i))
  suffices eq : (fun t (x y : (S.prod (X.prod Z)) i) =>
      (t = 0 → x.1 = y.1) ∧ tested (F.flag i) t x.2 y.2) =
      (fun t x y => tested (G.flag i) t ((e i).symm x) ((e i).symm y)) by
    exact (congrArg (Reads ((array S (point F Z)).g i)) eq).mp r
  funext t x y
  simp only [tested, he, EmbeddingLike.apply_eq_iff_eq]
  exact propext ⟨fun k => ⟨fun l => Prod.ext (k.1 l) (k.2.1 l), k.2.2⟩,
    fun k => ⟨fun l => congrArg Prod.fst (k.1 l), fun l => congrArg Prod.snd (k.1 l), k.2⟩⟩

end
end SectionConjecture.LogBound.TapWindows
