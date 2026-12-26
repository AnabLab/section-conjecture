import SectionConjecture.LogBound.TorusCharts.AuxiliaryRoutes
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectionGenerators
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

/-!
# The generation condition (R4) from a spanning local system

Condition (R4) of the auxiliary routes (#2719, [M] 7149–7151): on each lift, the auxiliary
vectors transported along the paths to the base point contain a rational basis. Here the
transport is that of a local system with integral sections on a cover of the punctured lines
(OAI `HodgeBounds.Bell`): lift the path to the cover from a marked point over the base point
and read the sections at the end. If the sections span the rational space along the fibres
(`Bell.Spans`), there are paths with (R4).

* `ratCast`, `exists_fin_finiteIndex`: integral vectors whose rational span is everything
  contain `card I` of them generating a subgroup of finite index.
* `liftEnd`, `liftEnd_eq`: the end of the lift of a path in a line of the cover, and its value
  for the projection of a path in a fibre.
* `exists_spanning_paths`: paths in the lines, from the base point to the auxiliary point,
  whose transported sections generate a subgroup of finite index.
* `LineData.exists_generates`, `LineData.exists_auxiliary_of_spans`: (R4) for the paths of a
  `LineData`, and routes with (R1)–(R4).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusCharts.Centre

noncomputable section

open Submodule OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

section Rational

variable {I ι : Type*} [Fintype I]

/-- The rational reading of an integral vector. -/
def ratCast : (I → ℤ) →ₗ[ℤ] (I → ℚ) :=
  LinearMap.pi fun j => (Int.castAddHom ℚ).toIntLinearMap ∘ₗ LinearMap.proj j

/-- **Integral vectors spanning the rational space**: `card I` of them generate a subgroup of
finite index. -/
theorem exists_fin_finiteIndex (v : ι → I → ℤ) (h : span ℚ (Set.range (ratCast ∘ v)) = ⊤) :
    ∃ g : Fin (Fintype.card I) → ι, (AddSubgroup.closure (Set.range (v ∘ g))).FiniteIndex := by
  classical
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℚ (ratCast ∘ v)
  have : Finite κ := hli.finite
  have := Fintype.ofFinite κ
  have hκ : Fintype.card κ = Fintype.card I := by
    let hb := Module.Basis.mk hli (by rw [hsp, h])
    rw [← Module.finrank_eq_card_basis hb, Module.finrank_fintype_fun_eq_card]
  let e : Fin (Fintype.card I) ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  refine ⟨a ∘ e, ?_⟩
  have hz : LinearIndependent ℤ (v ∘ a) :=
    LinearIndependent.of_comp ratCast (hli.restrict_scalars' (R := ℤ))
  set N := span ℤ (Set.range (v ∘ a ∘ e))
  have hN : Module.finrank ℤ N = Module.finrank ℤ (I → ℤ) := by
    refine le_antisymm (Submodule.finrank_le N) ?_
    rw [Module.finrank_fintype_fun_eq_card, ← hκ]
    let w : κ → N := fun k => ⟨v (a k), subset_span ⟨e.symm k, by simp⟩⟩
    have hw : LinearIndependent ℤ w := LinearIndependent.of_comp N.subtype hz
    exact hw.fintype_card_le_finrank
  have : Finite ((I → ℤ) ⧸ N.toAddSubgroup) := Submodule.finiteQuotientOfFreeOfRankEq N hN
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  exact AddSubgroup.finiteIndex_of_finite_quotient

end Rational

section Lift

variable {T : Type} [TopologicalSpace T] (P : MarkedLines T)

/-- The condition for a path in `ℂ` to lift from `y`: it is continuous, starts at the point
of `y`, and stays in the line over the base of `y`. -/
def Liftable (y : P.Y) (γ : unitInterval → ℂ) : Prop :=
  Continuous γ ∧ γ 0 = P.z y ∧ ∀ s, (P.base y, γ s) ∈ P.dom

/-- The path in the domain of the cover traced by a liftable path. -/
def domPath {y : P.Y} {γ : unitInterval → ℂ} (h : Liftable P y γ) : C(unitInterval, P.dom) :=
  ⟨fun s => ⟨(P.base y, γ s), h.2.2 s⟩, (continuous_const.prodMk h.1).subtype_mk _⟩

/-- The traced path starts at the point of `y`. -/
theorem domPath_zero {y : P.Y} {γ : unitInterval → ℂ} (h : Liftable P y γ) :
    domPath P h 0 = P.loc y :=
  Subtype.ext (Prod.ext rfl h.2.1)

open Classical in
/-- **The end of the lift** from `y` of a path in the line over the base of `y`; `y` itself
for other paths. -/
def liftEnd (y : P.Y) (γ : unitInterval → ℂ) : P.Y :=
  if h : Liftable P y γ then
    (P.cover.exists_path_lifts (domPath P h) y (domPath_zero P h)).choose 1
  else y

/-- The lift of the projection of a path in a fibre ends where the path ends. -/
theorem liftEnd_eq {y z : P.Y} (w : Path y z) (hw : ∀ s, P.base (w s) = P.base y) :
    liftEnd P y (fun s => P.z (w s)) = z := by
  have h : Liftable P y (fun s => P.z (w s)) := by
    refine ⟨P.continuous_z.comp w.continuous, by change P.z (w 0) = P.z y; rw [w.source],
    fun s => ?_⟩
    rw [← hw s]
    exact P.mem (w s)
  simp only [liftEnd, h, ↓reduceDIte]
  obtain ⟨hΓ, h₀⟩ := (P.cover.exists_path_lifts (domPath P h) y (domPath_zero P h)).choose_spec
  have he := P.cover.eq_of_comp_eq
    (P.cover.exists_path_lifts (domPath P h) y (domPath_zero P h)).choose.continuous
    w.continuous ?_ 0 (h₀.trans w.source.symm)
  · rw [congrFun he 1, w.target]
  · rw [hΓ]
    funext s
    exact Subtype.ext (Prod.ext (hw s).symm rfl)

/-- **Paths with spanning transported sections.** If the sections of `gen` span the rational
space along the fibres, then on each line there are `card I` paths from the base point `b t`
to the auxiliary point whose lifts from `y₀ t` end at points where the sections of some names
generate a subgroup of finite index. -/
theorem exists_spanning_paths {I : Type} [Fintype I] (gen : Bell P I) (hs : gen.Spans)
    (b : T → ℂ) (hconn : ∀ t, IsPathConnected (P.U t : Set ℂ))
    (y₀ : T → P.Y) (hy₀ : ∀ t, P.co (y₀ t) = (t, b t)) :
    ∃ (γ : T → Fin (Fintype.card I) → unitInterval → ℂ)
      (name : T → Fin (Fintype.card I) → gen.Name),
      (∀ t k, Continuous (γ t k)) ∧ (∀ t k, γ t k 0 = b t) ∧
      (∀ t k, γ t k 1 = P.aux t) ∧ (∀ t k s, γ t k s ∈ P.U t) ∧
      ∀ t, (AddSubgroup.closure
        (Set.range fun k => gen.note (name t k) (liftEnd P (y₀ t) (γ t k)))).FiniteIndex := by
  suffices H : ∀ t, ∃ (γ : Fin (Fintype.card I) → unitInterval → ℂ)
      (name : Fin (Fintype.card I) → gen.Name),
      (∀ k, Continuous (γ k)) ∧ (∀ k, γ k 0 = b t) ∧ (∀ k, γ k 1 = P.aux t) ∧
      (∀ k s, γ k s ∈ P.U t) ∧
      (AddSubgroup.closure
        (Set.range fun k => gen.note (name k) (liftEnd P (y₀ t) (γ k)))).FiniteIndex by
    choose γ name h₁ h₂ h₃ h₄ h₅ using H
    exact ⟨γ, name, h₁, h₂, h₃, h₄, h₅⟩
  intro t
  have hb : P.base (y₀ t) = t := congrArg Prod.fst (hy₀ t)
  have hz : P.z (y₀ t) = b t := congrArg Prod.snd (hy₀ t)
  have hbt : b t ∈ P.U t := by
    have := P.mem (y₀ t)
    rw [hb, hz] at this
    exact this
  -- a path from the base point to the auxiliary point, lifted from `y₀ t`
  obtain ⟨q, hqm⟩ := (hconn t).joinedIn _ hbt _ (P.aux_mem_U t)
  have hq : Liftable P (y₀ t) q := ⟨q.continuous, by rw [q.source, hz],
    fun s => by rw [hb]; exact hqm s⟩
  obtain ⟨Γ, hΓ, hΓ₀⟩ := P.cover.exists_path_lifts (domPath P hq) (y₀ t) (domPath_zero P hq)
  have hΓb : ∀ s, P.base (Γ s) = t := fun s => by
    change (P.loc (Γ s)).val.1 = t
    rw [show P.loc (Γ s) = domPath P hq s from congrFun hΓ s]
    exact hb
  let y := Γ 1
  have hyl : y ∈ P.landing := by
    change P.z (Γ 1) = P.aux (P.base (Γ 1))
    rw [hΓb]
    change (P.loc (Γ 1)).val.2 = _
    rw [show P.loc (Γ 1) = domPath P hq 1 from congrFun hΓ 1]
    exact q.target
  let p₀ : Path (y₀ t) y := ⟨Γ, hΓ₀, rfl⟩
  -- the spanning family at `y`
  let ι := {r : P.Y × gen.Name // r.1 ∈ P.landing ∧ JoinedIn (P.fiber (P.base y)) y r.1}
  let v : ι → I → ℤ := fun r => gen.note r.1.2 r.1.1
  have hv : span ℚ (Set.range (ratCast ∘ v)) = ⊤ := by
    rw [← hs y hyl]
    congr 1
    ext u
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r.1.1, r.2.1, r.2.2, r.1.2, rfl⟩
    · rintro ⟨z, hz, hj, i, rfl⟩
      exact ⟨⟨(z, i), hz, hj⟩, rfl⟩
  obtain ⟨g, hg⟩ := exists_fin_finiteIndex v hv
  -- the paths: up to `y`, then in the fibre to the chosen points
  let W : ∀ k, Path (y₀ t) (g k).1.1 := fun k => p₀.trans (g k).2.2.somePath
  have hW : ∀ k s, P.base (W k s) = P.base (y₀ t) := by
    intro k s
    rw [hb]
    simp only [W, Path.trans_apply]
    split_ifs
    · exact hΓb _
    · have := (g k).2.2.somePath_mem
        ⟨2 * s - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨by linarith, s.2.2⟩⟩
      exact this.trans (hΓb 1)
  refine ⟨fun k s => P.z (W k s), fun k => (g k).1.2, fun k => P.continuous_z.comp (W k).continuous,
    fun k => by simp [hz], fun k => ?_, fun k s => ?_, ?_⟩
  · simp only [Path.target]
    have h₁ := (g k).2.1
    have h₂ : P.base (g k).1.1 = t := by
      simpa [hb] using hW k 1
    change P.z (g k).1.1 = _
    rw [h₁, h₂]
  · change (t, P.z (W k s)) ∈ P.dom
    have := P.mem (W k s)
    rw [hW k s, hb] at this
    exact this
  · convert hg using 3
    ext k
    simp only [Function.comp_apply, v]
    rw [liftEnd_eq P (W k) (hW k)]

end Lift

section Line

open SAV OAI.NumberTheory.Transcendence Vertical AV

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L}

namespace LineData

variable {Q J : Type} [Finite Q]

/-- The punctured line at each lift is path connected: the complement of finitely many points
of `ℂ`. -/
theorem isPathConnected_line (D : B.LineData Q J) (σ : k →+* ℂ) (x : B.Fibre) :
    IsPathConnected (D.line σ x) := by
  have hl : D.line σ x = (Set.range fun q => σ (x (D.holes q)))ᶜ := by
    ext z
    simp [line, eq_comm]
  rw [hl]
  exact (Set.countable_range _).isPathConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)

variable [TopologicalSpace B.Fibre] (P : MarkedLines B.Fibre) {I : Type} [Fintype I]
  (gen : Bell P I) (y₀ : B.Fibre → P.Y)

/-- **The transport of the sections of `gen`** along a path at the lift `x`: lift the path from
the marked point `y₀ x` and read the section of name `a.2` at its end. -/
def noteTransport (x : B.Fibre) (a : Fin (Fintype.card I) × gen.Name)
    (γ : unitInterval → ℂ) : I → ℤ :=
  gen.note a.2 (liftEnd P (y₀ x) γ)

variable {P gen y₀} {D : B.LineData Q J} {σ : k →+* ℂ} {c : ℂ}

/-- **(R4) from a spanning local system.** If the lines of the cover are the punctured lines of
`D`, its auxiliary point is the auxiliary section `j`, the marked points `y₀` lie over the base
point, and the sections of `gen` span the rational space along the fibres, then there are paths
of `D` to `j` along which the transported sections generate a subgroup of finite index. -/
theorem exists_generates (j : J) (hU : ∀ x, (P.U x : Set ℂ) = D.line σ x)
    (haux : ∀ x, P.aux x = σ (x (D.aux j))) (hs : gen.Spans)
    (hy₀ : ∀ x, P.co (y₀ x) = (x, D.basePoint σ c x)) :
    ∃ R : D.Paths σ c (fun _ : Fin (Fintype.card I) × gen.Name => j),
      Generates (noteTransport P gen y₀) R.γ := by
  obtain ⟨γ, name, h₁, h₂, h₃, h₄, h₅⟩ := exists_spanning_paths P gen hs (D.basePoint σ c)
    (fun x => hU x ▸ isPathConnected_line D σ x) y₀ hy₀
  refine ⟨⟨fun x a => γ x a.1, fun x a => h₁ x a.1, fun x a => h₂ x a.1,
    fun x a => (h₃ x a.1).trans (haux x), fun x a s => hU x ▸ h₄ x a.1 s⟩, fun x => ?_⟩
  refine AddSubgroup.finiteIndex_of_le (H := AddSubgroup.closure
    (Set.range fun k => gen.note (name x k) (liftEnd P (y₀ x) (γ x k)))) ?_
  exact AddSubgroup.closure_mono (Set.range_subset_iff.2 fun k => ⟨(k, name x k), rfl⟩)

/-- **Routes with (R1)–(R4)** from a spanning local system on a cover of the punctured lines. -/
theorem exists_auxiliary_of_spans (h2 : ∃ q q' : Q, q ≠ q') (j : J)
    (hU : ∀ x, (P.U x : Set ℂ) = D.line σ x)
    (haux : ∀ x, P.aux x = σ (x (D.aux j))) (hs : gen.Spans)
    (hy₀ : ∀ x, P.co (y₀ x) = (x, D.basePoint σ c x)) :
    ∃ d : B.Routes (Option J) (Fin (Fintype.card I) × gen.Name) Q,
      Nonempty (d.Auxiliary σ) ∧ Generates (noteTransport P gen y₀) d.path :=
  exists_auxiliary h2 _ (exists_generates j hU haux hs hy₀)

end LineData

end Line

end

end SectionConjecture.LogBound.TorusCharts.Centre
