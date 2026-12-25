import SectionConjecture.LogBound.MarkedCharts.Coords
import SectionConjecture.LogBound.MarkedCharts.Sew
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.Room

/-!
# Mixed markings: one formal sheet in all variables

A mixed marking of a marked chart is a formal sheet of the level over the
centre in all the variables of (20.1) (`trmark.tex` l.222–256): the étale
coordinates `u` (with the movement `σ = u 0`) and a root `z^{1/e}` of the line
increment. It is a ring map to Puiseux series in `Option (Fin (g+1))`
(`none` is `z^{1/e}`) sending the base to its Taylor expansion at the centre
and the line coordinate to `c + z`. Its restrictions to the lines through
the centre are the markings of openai/math (`Restrict`), so that one mixed
marking serves all directions at once.
-/

namespace SectionConjecture.LogBound.MarkedCharts

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison MvPowerSeries

namespace Coords

variable {S : Bottom} (U : Coords S)

/-- The variables of a mixed marking: `none` is `z^{1/e}`, `some i` is `u_i`. -/
abbrev Var := Option (Fin (U.g + 1))

/-- The root variable `z^{1/e}` as a Puiseux series. -/
def zRoot : Puiseux U.Var qbar := HahnSeries.single (Pi.single none 1) 1

/-- The Taylor expansion at `q` as a Puiseux series in the mixed variables. -/
def baseSeries (q : S.A →+* qbar) : S.A →+* Puiseux U.Var qbar :=
  (sew U.Var qbar).comp ((rename (R := qbar) some).toRingHom.comp (U.taylor q))

theorem sew_X_none : sew U.Var qbar (X none) = U.zRoot := by
  classical
  have key : (Pi.single none 1 : U.Var → ℤ) = Sew.extend U.Var (Finsupp.single none 1) := by
    funext k
    rcases k with _ | k <;> simp [Sew.extend]
  rw [zRoot, key]
  refine HahnSeries.ext (funext fun i => ?_)
  rw [HahnSeries.coeff_single]
  by_cases h : 0 ≤ i
  · obtain ⟨j, rfl⟩ := (Sew.mem_range_extend i).mpr h
    rw [coeff_sew, coeff_X, Sew.extend_injective.eq_iff]
    congr
  · rw [coeff_sew_of_not_nonneg _ h]
    split_ifs with he
    · exact absurd ((Sew.mem_range_extend i).1 ⟨_, he.symm⟩) h
    · rfl

theorem isUnit_zRoot : IsUnit U.zRoot :=
  (Units.mkOfMulEqOne U.zRoot (HahnSeries.single (-Pi.single none 1) 1) (by
    rw [zRoot, HahnSeries.single_mul_single, add_neg_cancel, mul_one]; rfl)).isUnit

end Coords

namespace MarkedChart

variable {S : Bottom} (M : MarkedChart S) (U : Coords S)

/-- A mixed marking: a formal sheet of the level over the centre in all the
variables `(u, σ, z^{1/e})`. -/
structure IsMixed (χ : M.F.A →+* Puiseux U.Var qbar) : Prop where
  base (x : S.A) : χ (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x)) = U.baseSeries M.q x
  line : χ (algebraMap S.C.B M.F.A S.C.w) = U.baseSeries M.q S.c + U.zRoot ^ (M.e : ℕ)

/-- The mixed markings of a marked chart. -/
def MixedMarking : Type := {χ : M.F.A →+* Puiseux U.Var qbar // M.IsMixed U χ}

/-- A lift of the centre to the root room of openai/math, in all the
variables: the room `r` is finite étale over the line (Abhyankar), and `δ`
lifts the centre to power series in `(u, σ, z^{1/e})`, sending the line root
to `z^{1/e}`. One such lift gives the mixed marking and, by restriction, the
markings on all the lines through the centre, with the same cusp
determination. -/
structure RoomLift where
  r : Room S.c M.F M.e
  δ : r.E →+* MvPowerSeries U.Var qbar
  lift : δ.comp r.rail =
    Polynomial.eval₂RingHom ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none)

/-- Room lifts exist: openai/math's root room, a point over the centre, and
formal smoothness over the complete power series ring. -/
theorem nonempty_roomLift : Nonempty (M.RoomLift U) := by
  have := rootLaw
  obtain ⟨r⟩ := room_exists (C := S.C) (c := S.c) M.F M.pitch
  obtain ⟨δ₀, hδ₀⟩ := r.center M.clear
  let T := MvPowerSeries U.Var qbar
  let β : Polynomial S.A →+* T :=
    Polynomial.eval₂RingHom ((rename (R := qbar) some).toRingHom.comp (U.taylor M.q)) (X none)
  let _ := r.rail.toAlgebra
  let _ := β.toAlgebra
  have : Algebra.Etale (Polynomial S.A) r.E := r.rail_etale
  let _ : LinearOrder U.Var := LinearOrder.lift' (Fintype.equivFin U.Var) (Equiv.injective _)
  let I : Ideal T := Ideal.span (Set.range X)
  have hβ (p : Polynomial S.A) : constantCoeff (β p) = Polynomial.eval₂ M.q 0 p := by
    induction p using Polynomial.induction_on' with
    | add p p' hp hp' => simp only [map_add, hp, hp', Polynomial.eval₂_add]
    | monomial n a =>
      simp [β, Polynomial.eval₂_monomial, constantCoeff_rename, U.constantCoeff_taylor]
  let q₀ : r.E →ₐ[Polynomial S.A] T ⧸ I :=
    { toRingHom := (Ideal.Quotient.mk I).comp (C.comp δ₀)
      commutes' := fun p => by
        change Ideal.Quotient.mk I (C (δ₀ (r.rail p))) = Ideal.Quotient.mk I (β p)
        rw [PowerSeriesIdeal.mk_eq_iff, constantCoeff_C, hβ]
        exact RingHom.congr_fun hδ₀ p }
  obtain ⟨δ, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q₀
  exact ⟨⟨r, δ.toRingHom, RingHom.ext fun p => δ.commutes p⟩⟩

namespace RoomLift

variable {M U} (L : M.RoomLift U)

theorem sew_comp_lift : ((sew U.Var qbar).comp L.δ).comp L.r.rail =
    Polynomial.eval₂RingHom (U.baseSeries M.q) U.zRoot := by
  rw [RingHom.comp_assoc, L.lift]
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · simp [Coords.baseSeries]
  · simp [Coords.sew_X_none]

theorem exists_pass : ∃ k : L.r.M →+* Puiseux U.Var qbar,
    (∀ x, k (algebraMap L.r.E L.r.M x) = sew U.Var qbar (L.δ x)) ∧
    (∀ x : S.A, k (L.r.take (algebraMap S.C.B M.F.A (algebraMap S.A S.C.B x))) =
      U.baseSeries M.q x) ∧
    k (L.r.take (algebraMap S.C.B M.F.A S.C.w)) = U.baseSeries M.q S.c + U.zRoot ^ (M.e : ℕ) :=
  L.r.pass (U.baseSeries M.q) U.zRoot (fun _ => U.isUnit_zRoot) _ L.sew_comp_lift

/-- The map from the punctured room to mixed Puiseux series. -/
def pass : L.r.M →+* Puiseux U.Var qbar := L.exists_pass.choose

theorem pass_algebraMap (x : L.r.E) :
    L.pass (algebraMap L.r.E L.r.M x) = sew U.Var qbar (L.δ x) :=
  L.exists_pass.choose_spec.1 x

/-- The mixed marking of a room lift. -/
def marking : M.F.A →+* Puiseux U.Var qbar := L.pass.comp L.r.take

theorem isMixed : M.IsMixed U L.marking :=
  ⟨L.exists_pass.choose_spec.2.1, L.exists_pass.choose_spec.2.2⟩

end RoomLift

/-- Mixed markings exist. -/
theorem exists_isMixed : ∃ χ, M.IsMixed U χ :=
  let ⟨L⟩ := M.nonempty_roomLift U
  ⟨L.marking, L.isMixed⟩

end MarkedChart

end

end SectionConjecture.LogBound.MarkedCharts
