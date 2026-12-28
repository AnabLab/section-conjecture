import SectionConjecture.LogBound.AbelianPanel.Standard
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.HorizontalFlags
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Logic.Equiv.Fintype

/-!
# The relative abelian filtration in the order of the holomorphic letters

The pullbacks of forms on the abelian variety have half the dimension of the
Lie algebra of its universal vector extension. Order the rational basis before
choosing the matching de Rham frame or calibrating the relative periods.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink
open PeriodBounds MarkedSystems GeometricFamilies FlagInterpolation
open AGp Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel

private theorem support_card {ι V W : Type} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (b : Basis ι ℂ V) (p : V →ₗ[ℂ] W) (hp : Function.Surjective p)
    (I : Set ι) (hb : ∀ x : ι → ℂ,
      (∃ φ : Dual ℂ W, ∀ j, x j = φ (p (b j))) ↔ ∀ j ∉ I, x j = 0) :
    Nat.card I = finrank ℂ W := by
  classical
  let e : Dual ℂ W →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun φ j => φ (p (b j.val))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have zero (φ : Dual ℂ W) : ∀ j ∉ I, φ (p (b j)) = 0 :=
    (hb (fun j => φ (p (b j)))).mp ⟨φ, fun _ => rfl⟩
  have inj : Function.Injective e := by
    intro φ ψ hφ
    have same : φ.comp p = ψ.comp p := by
      apply b.ext
      intro j
      change φ (p (b j)) = ψ (p (b j))
      by_cases hj : j ∈ I
      · exact congrFun hφ ⟨j, hj⟩
      · rw [zero φ j hj, zero ψ j hj]
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := hp w
    exact DFunLike.congr_fun same v
  have onto : Function.Surjective e := by
    intro y
    let x : ι → ℂ := fun j => if hj : j ∈ I then y ⟨j, hj⟩ else 0
    obtain ⟨φ, hφ⟩ := (hb x).mpr (by intro j hj; simp [x, hj])
    refine ⟨φ, ?_⟩
    funext j
    change φ (p (b j.val)) = y j
    rw [← hφ]
    simp [x, j.property]
  have hd := (LinearEquiv.ofBijective e ⟨inj, onto⟩).finrank_eq
  rw [Subspace.dual_finrank_eq, finrank_fintype_fun_eq_card] at hd
  exact Nat.card_eq_fintype_card.trans hd.symm

variable {H : Hall} {G : AGp (Sp H.E)} {h : ℕ}

/-- The holomorphic coordinates can be put first over the ground field. -/
theorem adapted_lie_half (E : G.VecExt) (hg : G.AbVar) (hu : E.Universal)
    (a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)) :
    ∃ b : Basis (Fin h) H.E E.total.ratLie, ∀ x : Fin h → ℂ,
      (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
        x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔
        ∀ j ∉ ({i : Fin h | i.val < h / 2} : Set (Fin h)), x j = 0 := by
  classical
  have := UVETheory.assembled
  have := AGp.ExpTheory.assembled
  have rank := matching_rank E hg hu a
  obtain ⟨b, I, hb⟩ := adapted_lie E rank
  have card := support_card (extendBasis (base H) b) (E.p.d (base H))
    (E.seq.surj_d (base H)) I hb
  rw [finrank_lie_eq] at card
  have dim := hu.dim_av hg (base H)
  rw [Fintype.card_fin] at rank
  change E.total.dim = h at rank
  have hi : Fintype.card {i : Fin h // i ∈ I} = h / 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact card.trans (by omega)
  let e : {i : Fin h // i ∈ I} ≃ {i : Fin h // i.val < h / 2} :=
    Fintype.equivOfCardEq (hi.trans (Fintype.card_fin_lt_of_le (Nat.div_le_self h 2)).symm)
  let σ := e.extendSubtype
  refine ⟨b.reindex σ, fun x => ?_⟩
  have eq (j : Fin h) : extendBasis (base H) (b.reindex σ) j =
      extendBasis (base H) b (σ.symm j) := by
    simp only [extendBasis_apply, Basis.reindex_apply]
  constructor
  · rintro ⟨φ, hφ⟩ j hj
    have old : ∀ i ∉ I, x (σ i) = 0 := (hb (x ∘ σ)).mp ⟨φ, fun i => by
      change x (σ i) = _
      rw [hφ, eq, σ.symm_apply_apply]⟩
    have no : σ.symm j ∉ I := by
      intro hm
      have hy : (σ (σ.symm j)).val < h / 2 := e.extendSubtype_mem _ hm
      rw [σ.apply_symm_apply] at hy
      exact hj hy
    simpa only [σ.apply_symm_apply] using old _ no
  · intro hx
    obtain ⟨φ, hφ⟩ := (hb (x ∘ σ)).mpr (fun i hi => hx (σ i) (e.extendSubtype_not_mem i hi))
    refine ⟨φ, fun j => ?_⟩
    rw [eq]
    simpa only [Function.comp_apply, σ.apply_symm_apply] using hφ (σ.symm j)

theorem Standard.drape {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))} (A : Standard E Z a L) (v : H.Mark) (k : ℤ) :
    A.F.P.drape v k = std (relativeGrade A.support) k := by
  rw [Panel.drape, glSub_inv, OrderIso.symm_apply_eq, glSub_eq_map]
  exact congrFun (A.filtration v) k

/-- The degree-one rule for a standard panel in the chosen order. -/
theorem Standard.half_drape
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1)}
    {L : C(H.Mark, E.total.Lie (base H))} (A : Standard E Z a L)
    (hI : A.support = {i : Fin h | i.val < h / 2}) (v : H.Mark) (k : ℤ) :
    A.F.P.drape v k =
      std (Sum.elim (fun _ => 0) (fun i : Fin h => if i.val < h / 2 then 1 else 0)) k := by
  have e : relativeGrade A.support =
      Sum.elim (fun _ => 0) (fun i : Fin h => if i.val < h / 2 then 1 else 0) := by
    funext j
    rcases j with ⟨⟩ | i
    · rfl
    · by_cases hi : i.val < h / 2 <;> simp [relativeGrade, hI, Set.indicator, hi]
  rw [A.drape, e]

/-- Retain the given Lie basis and use the same period row for every mark. -/
theorem standard_half (E : G.VecExt) (Z : E.total.pt (Sp.pt (algebraMap H.E H.A)))
    (hg : G.AbVar) (hu : E.Universal)
    (a : Basis (Fin h) ℚ ((single G.alg).HB (base H) ℚ 1))
    (L : C(H.Mark, E.total.Lie (base H)))
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (b : Basis (Fin h) H.E E.total.ratLie)
    (hb : ∀ x : Fin h → ℂ, (∃ φ : Dual ℂ (G.Lie (base H)), ∀ j,
      x j = φ (E.p.d (base H) (extendBasis (base H) b j))) ↔
        ∀ j ∉ ({i : Fin h | i.val < h / 2} : Set (Fin h)), x j = 0) :
    ∃ A : Standard E Z a L, A.b = b ∧ A.support = {i : Fin h | i.val < h / 2} ∧
      ∀ v k, A.F.P.drape v k =
        std (Sum.elim (fun _ => 0) (fun i : Fin h => if i.val < h / 2 then 1 else 0)) k := by
  obtain ⟨d, hd⟩ := exists_matching_d E hg hu b
  obtain ⟨F, Ω, ho, hr, hw, hf⟩ := calibrated_periods E Z hg hu a d b hd L hL
  have hp : Coefficients.Moderate F.P.P := moderate E Z hg L hL (extendBasis (base H) b) Ω F.P.P hr
  let I : Set (Fin h) := {i | i.val < h / 2}
  obtain ⟨weight, filtration, floor⟩ := standard_shapes F.P I hw (by
    intro v p x
    rw [hf, hb (fun j => x (.inr j))])
  let A : Standard E Z a L := ⟨b, d, hd, F, Ω, ho, hr, hp, I, weight, filtration, floor⟩
  exact ⟨A, rfl, rfl, A.half_drape rfl⟩

end SectionConjecture.LogBound.AbelianPanel
