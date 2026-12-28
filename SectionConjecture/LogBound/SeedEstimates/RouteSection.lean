import SectionConjecture.LogBound.SeedEstimates.TurnFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.SpreadDescent.GenericPaths

/-!
# Arithmetic transport from the split lattice on a central incidence

Trmark 188–211 and 299–318. Use one section and projection before
passing to any finite level. A path can be tested by closing it at
a generic mark, where it comes from an embedding return.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems

variable {H : Hall} {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The same return tests the transports of every system on the desk. -/
theorem route_return (s t : H.Mark) (r : H.Route (H.loc s) (H.loc t)) :
    ∃ q : EmbeddingReturn H, ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      (X : ArithmeticSystem 2 H ι), X.tr s t r = X.tr q.x q.y q.route := by
  obtain ⟨v, hv⟩ := H.dense_loc_injective.nonempty
  let a : Path.Homotopic.Quotient v s := ⟦PathConnectedSpace.somePath v s⟧
  let b : Path.Homotopic.Quotient t v := ⟦PathConnectedSpace.somePath t v⟧
  obtain ⟨σ, c, e⟩ := H.via_full hv hv
    (((H.sail (a.map H.loc)).trans r).trans (H.sail (b.map H.loc)))
  refine ⟨⟨v, v, σ.toRingHom, RingHom.ext c⟩, ?_⟩
  intro ι _ _ X
  change X.tr s t r = X.tr v v (H.via σ.toRingHom c)
  rw [e, X.tr_trans _ t, X.tr_trans _ s, X.tr_sail, X.tr_sail, one_mul, mul_one]

/-- An integral projection with a fixed section. Either one may be the
equivariant map, according to the orientation of the incidence. -/
structure RouteSection (I J : Type) [Fintype I] [DecidableEq J] where
  proj : Matrix J I ℤ
  incl : Matrix I J ℤ
  split : proj * incl = 1

namespace RouteSection

variable (d : RouteSection I J) {R : Type} [CommRing R]

def cut (M : Matrix I I R) : Matrix J J R :=
  d.proj.map (Int.castRingHom R) * M * d.incl.map (Int.castRingHom R)

omit [Fintype J] in
@[simp] theorem cut_one : d.cut (1 : Matrix I I R) = 1 := by
  rw [cut, Matrix.mul_one, ← Matrix.map_mul, d.split, Matrix.map_one _ (map_zero _) (map_one _)]

omit [DecidableEq I] [Fintype J] in
theorem map_cut {S : Type} [CommRing S] (f : R →+* S) (M : Matrix I I R) :
    (d.cut M).map f = d.cut (M.map f) := by
  have e {ι κ : Type} (B : Matrix ι κ ℤ) :
      (B.map (Int.castRingHom R)).map f = B.map (Int.castRingHom S) := by
    ext i j
    exact map_intCast f _
  rw [cut, Matrix.map_mul, Matrix.map_mul, e, e, cut]

variable (X : ArithmeticSystem 2 H I)

/-- Multiplicativity is only required along composable arithmetic paths. -/
def Compatible : Prop :=
  ∀ (s t u : H.Mark) (r : H.Route (H.loc s) (H.loc t)) (v : H.Route (H.loc t) (H.loc u)),
    d.cut (X.tr s u (r.trans v)).val = d.cut (X.tr t u v).val * d.cut (X.tr s t r).val

private theorem change_inv (h : d.Compatible X) {s t : H.Mark} (r : H.Route (H.loc s) (H.loc t)) :
    d.cut (X.tr s t r).val * d.cut (X.tr t s r.symm).val = 1 := by
  rw [← h t s t r.symm r]
  simp [X.tr_refl]

private theorem dock_inv (h : d.Compatible X) {s t : H.Mark} (e : H.loc s = H.loc t) :
    d.cut (X.shift s t e).val * d.cut (X.shift t s e.symm).val = 1 := by
  apply Matrix.map_injective (algebraMap ℚ ℚ_[2]).injective
  beta_reduce
  rw [Matrix.map_mul, d.map_cut, d.map_cut, Matrix.map_one _ (map_zero _) (map_one _)]
  have m := h t s t (H.dock e.symm) (H.dock e)
  rw [← H.dock_trans, show e.symm.trans e = rfl from rfl, H.dock_rfl,
    X.tr_refl, X.tr_dock, X.tr_dock] at m
  exact m.symm.trans d.cut_one

/-- The projected action on the same desk, with its rational changes
of marking. The section need not intertwine the transports. -/
def system (h : d.Compatible X) : ArithmeticSystem 2 H J where
  tr s t r := ⟨d.cut (X.tr s t r).val, d.cut (X.tr t s r.symm).val,
    d.change_inv X h r, by simpa using d.change_inv X h r.symm⟩
  shift s t e := ⟨d.cut (X.shift s t e).val, d.cut (X.shift t s e.symm).val,
    d.dock_inv X h e, d.dock_inv X h e.symm⟩
  continuous_tr s t := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_const.matrix_mul (Units.continuous_val.comp (X.continuous_tr s t))).matrix_mul
        continuous_const
    · change Continuous (fun r : H.Route (H.loc s) (H.loc t) => d.cut (X.tr t s r.symm).val)
      simp_rw [X.tr_symm]
      exact (continuous_const.matrix_mul (Units.continuous_val.comp
        (continuous_inv.comp (X.continuous_tr s t)))).matrix_mul continuous_const
  tr_trans s t u r v := Units.ext (h s t u r v)
  tr_sail s t q := by
    apply Units.ext
    change d.cut (X.tr s t (H.sail (q.map H.loc))).val = 1
    rw [X.tr_sail]
    exact d.cut_one
  tr_dock s t e := by
    apply Units.ext
    change d.cut (X.tr s t (H.dock e)).val = (d.cut (X.shift s t e).val).map (algebraMap ℚ ℚ_[2])
    rw [X.tr_dock, map_cut]
    rfl

end RouteSection
end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Motion
