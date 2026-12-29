import SectionConjecture.LogBound.AbelianPanel.MarkPanel
import SectionConjecture.LogBound.TorusCharts.ScalarJets

/-!
# One ordinary chart for the relative abelian panel and Kummer anchors

For #2719 and #2721, trperiod 1092–1157. Retain the chart map, the
embedding at the generic point and the lifts of the section. The adapted
Lie basis may depend on the chart because the connection itself gives
the logarithmic derivatives on its desk.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix MvPolynomial SAV

namespace SectionConjecture.LogBound.TorusCharts.ScalarOpen

open AbelianPanel MarkedCharts PeriodFlags Vertical Function

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [Algebra k ℂ] {G : AbVar k} {n : ℕ} {V : Universal G n} (U : ScalarOpen V.family)
    (K : Type) [Field K] [CharZero K] [Algebra k K]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K ℂ] [IsScalarTower k K ℂ]

local notation "R₀" => MvPolynomial (Fin n) U.C.R
local notation "B₀" => Localization.Away U.h
local notation "d₀" => n + AGp.dim (model G)

/-- Choose the entire chart before the initial logarithms and Betti
basis. The two desk evaluations use the original embedding into ℂ.

The abelian model on the chart is the base change of a model `Y₂` over a number field `K₂`
fixed beforehand (`a₂`, `b₂`): its carts factor through carts to `Y₂` and to its vector
extension (trperiod 1145–1155, trmark 95–107). -/
def JointDesk {P : V.family.B k} (o : U.At P) (F₀ : IntermediateField ℚ k)
    (s : Set B₀) {K₂ : IntermediateField ℚ ℂ} {u₂ : Sp k ⟶ Sp K₂} {Y₂ : AGp (Sp K₂)}
    {E₂ : Y₂.VecExt} (a₂ : Cart u₂ (model G) Y₂) (b₂ : Cart u₂ V.E.total E₂.total) : Prop :=
  letI := U.domain o
  letI : Algebra.IsAlgebraic R₀ K :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K K)
  let f := eval₂Hom (algebraMap k B₀) (fun j => ((U.atCentre o).y j).val)
  let hh : U.h ≠ 0 := fun h => o.regular (by rw [h, map_zero])
  let inj := IsFractionRing.injective R₀ K
  ∃ (A : RationalChart f) (_ : F₀ ≤ A.F) (H : Hall) (e : H.A ≃+* A.R),
    s ⊆ Set.range A.incl ∧ H.E = A.field (algebraMap k ℂ) ∧
    (∀ a : H.A, H.eval H.zero a = algebraMap k ℂ ((U.atCentre o).centre (A.incl (e a)))) ∧
    ∃ (y : Fin d₀ → H.Aˣ) (hy : ∀ j, y j ≠ 1) (hi : Complex.I ∈ H.E),
      (∀ j, e (y j) = A.chart (MvPolynomial.X j)) ∧
      (∀ j, A.incl (e (y j)) = ((U.atCentre o).y j).val) ∧
      (∀ (a : Fin d₀ → ℂ) (ha : ∀ j, Complex.exp (a j) = H.eval H.zero (y j)),
        KummerPanel.FamilyAnchors y hy hi a ha) ∧
      ∃ (F : IntermediateField ℚ ℂ) (D : Desk F) (σ : F →+* K) (p : Pass D H),
        Bijective p.ψ ∧ (letI := D.val.toAlgebra; IsFractionRing D.A F) ∧
        (∀ a, σ (D.val (p.ψ a)) = U.toField hh inj (A.incl (e a))) ∧
        (∀ a, algebraMap K ℂ (σ a) = a.val) ∧
        ∃ (u : Sp k ⟶ Sp H.E) (Y : AGp (Sp H.E)) (B : Y.VecExt)
          (a : Cart u (model G) Y) (b : Cart u V.E.total B.total)
          (eu : u.pt (Vertical.base k ℂ) = AbelianPanel.base H)
          (Z : B.total.pt (Sp.pt (algebraMap H.E H.A))),
          Y.AbVar ∧ B.Universal ∧ b.Comm a V.E.p B.p ∧
          atMark B.total Z (p.lift D.zero) = b.pt eu (V.E.total.map (algebraMap K ℂ)
            (by simp [Vertical.base, IsScalarTower.algebraMap_eq k K ℂ]) (U.generic K)) ∧
          (∃ (h : K₂ ≤ H.E) (c : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) Y Y₂)
            (cE : Cart (Sp.map (IntermediateField.inclusion h).toRingHom) B.total E₂.total),
            a.alg.hom ≫ c.alg.hom = a₂.alg.hom ∧ b.alg.hom ≫ cE.alg.hom = b₂.alg.hom) ∧
          Nonempty (Basis (Fin d₀) ℚ ((single Y.alg).HB (AbelianPanel.base H) ℚ 1)) ∧
          (∃ c, B.total.exp (AbelianPanel.base H) c = atMark B.total Z H.zero) ∧
          ∀ (α : Basis (Fin d₀) ℚ ((single Y.alg).HB (AbelianPanel.base H) ℚ 1))
            (c : B.total.Lie (AbelianPanel.base H)),
            B.total.exp (AbelianPanel.base H) c = atMark B.total Z H.zero →
            ∃ L : C(H.Mark, B.total.Lie (AbelianPanel.base H)),
              L H.zero = c ∧ (∀ v, B.total.exp (AbelianPanel.base H) (L v) = atMark B.total Z v) ∧
              ∃ (std : Standard B Z α L) (t : FlagData F d₀),
                (∀ j, t.y j = D.val (p.ψ (y j))) ∧
                JetOver σ t (U.flagData hh inj (b.liftBasis std.b))

set_option maxHeartbeats 400000 in
/-- The same chart works for both systems, retaining all previously
requested constants and regular functions. -/
theorem joint_desk {P : V.family.B k} (o : U.At P) (hp : 0 < d₀) :
    ∃ (K₂ : IntermediateField ℚ ℂ) (_ : NumberField K₂) (u₂ : Sp k ⟶ Sp K₂)
      (Y₂ : AGp (Sp K₂)) (E₂ : Y₂.VecExt) (a₂ : Cart u₂ (model G) Y₂)
      (b₂ : Cart u₂ V.E.total E₂.total),
      u₂.pt (Vertical.base k ℂ) = Vertical.base K₂ ℂ ∧ Y₂.AbVar ∧
      ∀ (F₀ : IntermediateField ℚ k) [FiniteDimensional ℚ F₀] (s : Set B₀), s.Finite →
        U.JointDesk K o F₀ s a₂ b₂ := by
  have := U.domain o
  have : Algebra.IsAlgebraic R₀ K :=
    IsFractionRing.comap_isAlgebraic_iff.mpr (inferInstance : Algebra.IsAlgebraic K K)
  let hh : U.h ≠ 0 := fun h => o.regular (by rw [h, map_zero])
  let inj := IsFractionRing.injective R₀ K
  obtain ⟨K₂, hK₂, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, F₁, hF, l, modelAt⟩ :=
    model_on_desk U hh inj (U.toField_injective hh)
  refine ⟨K₂, hK₂, u₂, Y₂, E₂, a₂, b₂, hu₂, hY₂, fun F₀ _ s hs => ?_⟩
  obtain ⟨b₀⟩ := V.exists_lieBasis hp
  obtain ⟨A, hA, H, e, hit, he, zero, y, hy, hi, ey, ay, anchors, F, D, σ, p, T,
      bij, frac, val, agree, coord, jets⟩ := U.jet_desk o (algebraMap k ℂ) (algebraMap K ℂ)
    (fun a => (IsScalarTower.algebraMap_apply k K ℂ a).symm)
    (F₀ ⊔ F₁) (s ∪ (l : Set B₀)) (hs.union l.finite_toSet) b₀
  have large : F₁.map (algebraMap k ℂ).toRatAlgHom ≤ H.E := by
    rw [he]
    exact IntermediateField.map_mono _ (le_sup_right.trans hA)
  let f := A.incl.comp e.toRingHom
  have cover : ∀ x ∈ l, x ∈ Set.range f := by
    intro x hx
    obtain ⟨v, rfl⟩ := hit (Or.inr hx)
    exact ⟨e.symm v, congrArg A.incl (e.apply_symm_apply _)⟩
  obtain ⟨u, Y, B, a, b, eu, Z, hY, hB, comm, hgen, hfix⟩ :=
    modelAt large f (A.inj.comp e.injective) cover D σ p val agree
  have choices := betti_of_cart hY hB b b₀
  refine ⟨A, le_sup_left.trans hA, H, e, fun _ hx => hit (Or.inl hx), he, zero, y, hy,
    hi, ey, ay, anchors, F, D, σ, p, bij, frac, val, agree, u, Y, B, a, b, eu, Z,
    hY, hB, comm, hgen, hfix, choices,
    (marked_standard hY hB Z (Classical.choice choices)).1, ?_⟩
  intro α c hc
  obtain ⟨L, L₀, log, ⟨std⟩⟩ := (marked_standard hY hB Z α).2 c hc
  obtain ⟨t, ht, actual⟩ := std.scalar_jets U log D p b eu hgen hh inj T σ jets.coord agree
  exact ⟨L, L₀, log, std, t, fun i => (congrFun ht i).trans (coord i), actual⟩

end SectionConjecture.LogBound.TorusCharts.ScalarOpen
