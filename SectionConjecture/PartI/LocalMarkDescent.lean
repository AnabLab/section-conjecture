import SectionConjecture.Inputs.Classical
import SectionConjecture.PartI.MarkedGraphs
import SectionConjecture.PartI.MarkedTests
import SectionConjecture.PartI.MarkedSection
import SectionConjecture.PartI.LocalCentralizer
import SectionConjecture.PartI.ResidueTwist
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Local descent of the marks

Draft Lemma 8.2 (`lem:graph`, cutjoint.tex l.163–168): "The marked points descend as well. For
each permitted place of `F` the marks over `L` are equivariant under `Gal(L/F)` by construction
of `H`. This gives a point over that completion of `F`, with the indicated section after
restriction. Equality of local sections descends by the same centralizer argument."

Let `FE` be the function field of a curve over a number field `E`, with a geometrically abelian
section `fE`, and let `w` be a finite place of `E`. Consider a residue map `r` on a valuation
subring `W` of `Ω_{FE}` that is the chosen embedding `Ē → Ē_w` on the constants and is
equivariant over an open subgroup of `G_{E_w}`, through decomposition elements representing `fE`
modulo the closed commutator subgroup of the geometric kernel. This is what a mark of the original
section gives after the descent. We state that `r` is then equivariant under all of `G_{E_w}`
(its point is defined over `E_w`), and that the local section of a mark that agrees with `fE` over
an open subgroup agrees with it over all of `G_{E_w}`.

The draft gets the equivariance from the construction of `H`. In Lean the group
`markGraphSubgroup` only sees odd primes, so we argue through the injectivity of the local Kummer
map instead. Neither statement depends on the residue characteristic: both hold over `2`.
-/

noncomputable section

namespace SectionConjecture.PartI

open IsDedekindDomain
open scoped _root_.NumberField

attribute [local instance] MarkedPlace.alg MarkedPlace.tower

variable {E FE : Type} [Field E] [NumberField E] [Field FE] [Algebra E FE]

/-- **The point of a descended mark is defined over the completion** (draft Lemma 8.2,
`lem:graph`, cutjoint.tex l.163–167: the marks "are equivariant under `Gal(L/F)` … This gives a
point over that completion of `F`, with the indicated section after restriction"). Let `r` be a
residue map, with maximal domain, on a valuation subring `W` of `Ω_{FE}` containing the algebraic
constants `Ē`. Suppose that on the constants `r` is the chosen embedding `Ē → Ē_w` through `φE`,
and that it is equivariant over an open subgroup `U` of `G_{E_w}`, through elements of the
decomposition group of `W` that represent `fE` modulo `closure ⁅Δ, Δ⁆`. Then `r` is equivariant
under every `g ∈ G_{E_w}`: some element of the decomposition group of `W` acts through `r` as `g`
does.

The draft deduces the equivariance from the construction of `H`, but `IsMarkGraph` only sees odd
primes. The argument below works at every finite place, also over `2`.

Proof sketch. On `W ∩ FE`, `r` is a point `x` of the curve over the fixed field `L` of an open
normal subgroup `N ≤ U`; `L` is finite and Galois over `E_w`. For `γ ∈ G_{E_w}`, let `σ`
represent `fE` at the inverse of the restriction of `γ`. Then `z ↦ γ (r (σ z))` on `σ⁻¹ W` is a
residue map of the same kind, at the point `γ x`, whose decomposition elements over `N` are the
conjugates by `σ`. These represent `fE` too, since `fE` is multiplicative modulo
`closure ⁅Δ, Δ⁆`. So `x` and `γ x` have the same abelian point section over `L`, and the Kummer
class of `[x] - [γ x] ∈ J(L)` vanishes. The Kummer map of `J(L)` is injective, since `J(L)` has no
nonzero element divisible by every integer (`AV.Local.eq_zero_of_forall_nsmul_local`; Mattuck,
*Abelian varieties over p-adic ground fields*, Ann. of Math. 62 (1955)), and the Abel–Jacobi map
is injective in positive genus. So `γ x = x`: the point is defined over `E_w`. Then `r` and
`g ∘ r` are residue maps at the same point, and the decomposition group of `W` acts transitively
on those (Bourbaki, *Commutative Algebra*, Ch. V, §2, no. 2, Thm. 2).

This needs further decomposition. -/
theorem exists_decomposition_lift_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 2 ≤ genus E FE)
    {fE : GK E FE → Pi1 E FE} (hres : ∀ g, pi1Res E FE (fE g) = g)
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE) (w : HeightOneSpectrum (𝓞 E))
    (W : ValuationSubring (Ω FE)) [Algebra E W] [IsScalarTower E W (Ω FE)]
    (r : W →ₐ[E] AlgebraicClosure (SAV.Place.finite w).Completion)
    (c : Kbar E FE →ₐ[E] W) (hc : ∀ x, (c x : Ω FE) = x)
    (hon : ∀ x, r (c (φE x)) = ((SAV.Place.finite w).lift E).top x)
    (hmax : ∀ z : W, r z ≠ 0 → (z : Ω FE)⁻¹ ∈ W)
    (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hU : ∀ g ∈ U, ∃ τ : ValuationSubring.decompositionSubgroup FE W,
      (τ.val : Pi1 E FE) * (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ∧
      ∀ z : W, r (τ • z) = g (r z))
    (g : SAV.GK (SAV.Place.finite w).Completion) :
    ∃ τ : ValuationSubring.decompositionSubgroup FE W, ∀ z : W, r (τ • z) = g (r z) := by
  have : CharZero FE := charZero_of_injective_algebraMap (algebraMap E FE).injective
  set lw := (SAV.Place.finite w).lift E
  let ρ : SAV.GK (SAV.Place.finite w).Completion →* GK E FE :=
    φE.autCongr.toMonoidHom.comp lw.res
  -- move `r` by a representative `σ₀` of `fE` at `g`, and by `g`
  obtain ⟨σ₀, hσ₀⟩ := QuotientGroup.mk_surjective (fE (ρ g))
  have hresσ₀ : res E FE σ₀ = ρ g := by
    have h := hres (ρ g)
    rw [← hσ₀] at h
    exact h
  obtain ⟨Z, _, _, s, cZ, hcZ, hsc, hmaxZ, hsF, hconj⟩ := exists_conj_residue r c hc hmax σ₀ g
  have hconst (x : Kbar E FE) : r (c x) = s (cZ x) := by
    obtain ⟨y, rfl⟩ := φE.surjective x
    have h : res E FE σ₀⁻¹ (φE y) = φE ((lw.res g)⁻¹ y) := by
      rw [map_inv, hresσ₀]
      simp [ρ, AlgEquiv.autCongr_apply]
    rw [hsc, h, hon, hon, ← lw.res_spec, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]
  -- `s` is equivariant over `U ∩ g U g⁻¹`, through elements representing `fE`
  have hcont : Continuous (MulAut.conj g⁻¹).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  let V := U ⊓ OpenSubgroup.comap (MulAut.conj g⁻¹).toMonoidHom hcont U
  have hV : ∀ h ∈ V, ∃ (σ : ValuationSubring.decompositionSubgroup FE W)
      (τ : ValuationSubring.decompositionSubgroup FE Z),
      ((σ.val * τ.val⁻¹ : Gal(Ω FE / FE)) : Pi1 E FE) ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure ∧
      (∀ z : W, r (σ • z) = h (r z)) ∧ ∀ z : Z, s (τ • z) = h (s z) := by
    intro h hh
    have hh2 : g⁻¹ * h * g ∈ U := by
      have := (OpenSubgroup.mem_inf.mp hh).2
      rw [OpenSubgroup.mem_comap] at this
      simpa [MulAut.conj_apply] using this
    obtain ⟨τ₁, hτ₁₀, hτ₁r⟩ := hU h (OpenSubgroup.mem_inf.mp hh).1
    have hτ₁ : (τ₁.val : Pi1 E FE) * (fE (ρ h))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure :=
      hτ₁₀
    obtain ⟨τ₂, hτ₂₀, hτ₂r⟩ := hU (g⁻¹ * h * g) hh2
    have hτ₂ : (τ₂.val : Pi1 E FE) * (fE (ρ (g⁻¹ * h * g)))⁻¹ ∈
        (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure :=
      hτ₂₀
    obtain ⟨τ', hτ'v, hτ'r⟩ := hconj τ₂ _ hτ₂r
    have hgh : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
    rw [hgh] at hτ'r
    refine ⟨τ₁, τ', ?_, hτ₁r, hτ'r⟩
    have h2 := mul_mul_inv_mem_of_mem hab (x := (σ₀ : Pi1 E FE)) (a := ρ g)
      (by rw [hσ₀, mul_inv_cancel]; exact one_mem _) hτ₂
    have hρ : ρ g * ρ (g⁻¹ * h * g) * (ρ g)⁻¹ = ρ h := by
      rw [← map_inv, ← map_mul, ← map_mul, hgh]
    rw [hρ, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      ← hτ'v] at h2
    have := mul_mem hτ₁ (inv_mem h2)
    rwa [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul] at this
  -- the point of `r` is defined over `E_w`
  have hpt (y : FE) (hy : algebraMap FE (Ω FE) y ∈ W) :
      r ⟨_, hy⟩ = g (r ⟨_, hy⟩) := by
    obtain ⟨hyZ, heq⟩ := eq_of_mod_commutator_of_openSubgroup ci hFE (by omega) w r s c cZ hc
      hcZ hconst hmax hmaxZ V hV y hy
    obtain ⟨_, hs'⟩ := hsF y hy
    exact heq.trans hs'
  -- so `r` and `g ∘ r` are conjugate by the decomposition group
  obtain ⟨κ, -, hκW, hκr⟩ := exists_galois_apply_eq_of_agree (algebraMap FE (Ω FE)).fieldRange
    le_rfl W r.toRingHom ((SAV.galHom E g).toRingHom.comp r.toRingHom) hmax
    (fun z hz ↦ hmax z fun h0 ↦ hz (by simp [h0])) (by
      rintro _ ⟨y, rfl⟩ hy
      exact hpt y hy)
  have hκ : κ ∈ ValuationSubring.decompositionSubgroup FE W := by
    open scoped Pointwise in
    (refine MulAction.mem_stabilizer_iff.mpr ?_
     ext x
     rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← hκW, AlgEquiv.smul_def,
       AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply])
  exact ⟨⟨κ, hκ⟩, fun z ↦ hκr z z.2 ((hκW z).mpr z.2)⟩

/-- Suppose that two homomorphisms agree at `h` and at `g h g⁻¹`. Then `τ(g)⁻¹ σ(g)` commutes
with `τ(h)`. This is the conjugation step of the centralizer argument in draft Lemma 8.2
(`lem:graph`, cutjoint.tex l.167–168). -/
theorem conj_inv_mul_eq_of_eq {G Q : Type*} [Group G] [Group Q] (σ τ : G →* Q) {g h : G}
    (hh : σ h = τ h) (hgh : σ (g * h * g⁻¹) = τ (g * h * g⁻¹)) :
    (τ g)⁻¹ * σ g * τ h * ((τ g)⁻¹ * σ g)⁻¹ = τ h := by
  simp only [map_mul, map_inv, hh] at hgh
  calc (τ g)⁻¹ * σ g * τ h * ((τ g)⁻¹ * σ g)⁻¹
      = (τ g)⁻¹ * (σ g * τ h * (σ g)⁻¹) * τ g := by group
    _ = (τ g)⁻¹ * (τ g * τ h * (τ g)⁻¹) * τ g := by rw [hgh]
    _ = τ h := by group

/-- **Equality of sections extends from an open subgroup** (draft Lemma 8.2, `lem:graph`,
cutjoint.tex l.167–168). Let `S` and `T` be maps to `P`, multiplicative modulo a normal subgroup
`N`, with the same image under `π`. Suppose that an element of `π.ker` that commutes modulo `N`
with the image under `T` of some open subgroup lies in `N`. If `S` and `T` agree modulo `N` on an
open subgroup `U`, they agree modulo `N` everywhere: `T(g)⁻¹ S(g)` commutes modulo `N` with `T(h)`
for every `h` in `U ∩ g⁻¹ U g`. -/
theorem mul_inv_mem_of_centralizer {G P Q : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group P] [Group Q] (π : P →* Q) (N : Subgroup P) [N.Normal]
    (S T : G → P) (hπ : ∀ g, π (S g) = π (T g))
    (hS : ∀ g h, S (g * h) * (S g * S h)⁻¹ ∈ N) (hT : ∀ g h, T (g * h) * (T g * T h)⁻¹ ∈ N)
    (hcent : ∀ (V : OpenSubgroup G) (a : P), a ∈ π.ker →
      (∀ g ∈ V, a * T g * a⁻¹ * (T g)⁻¹ ∈ N) → a ∈ N)
    (U : OpenSubgroup G) (hU : ∀ g ∈ U, S g * (T g)⁻¹ ∈ N) (g : G) :
    S g * (T g)⁻¹ ∈ N := by
  let q := QuotientGroup.mk' N
  have hq (x : P) : q x = 1 ↔ x ∈ N := QuotientGroup.eq_one_iff x
  let σ : G →* P ⧸ N := MonoidHom.mk' (fun g ↦ q (S g)) fun g h ↦ by
    have h1 : q (S (g * h) * (S g * S h)⁻¹) = 1 := (hq _).mpr (hS g h)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using h1
  let τ : G →* P ⧸ N := MonoidHom.mk' (fun g ↦ q (T g)) fun g h ↦ by
    have h1 : q (T (g * h) * (T g * T h)⁻¹) = 1 := (hq _).mpr (hT g h)
    simpa only [map_mul, map_inv, mul_inv_eq_one] using h1
  have hστ (h : G) (hh : h ∈ U) : σ h = τ h := by
    have h1 : q (S h * (T h)⁻¹) = 1 := (hq _).mpr (hU h hh)
    rw [map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  let c : G →* G := (MulAut.conj g).toMonoidHom
  have hc : Continuous c := by
    change Continuous fun h : G ↦ g * h * g⁻¹
    exact IsTopologicalGroup.continuous_conj g
  have hker : (T g)⁻¹ * S g ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hπ, inv_mul_cancel]
  have hN : (T g)⁻¹ * S g ∈ N := by
    refine hcent (U ⊓ U.comap c hc) _ hker fun h hh ↦ (hq _).mp ?_
    obtain ⟨h1, h2⟩ := OpenSubgroup.mem_inf.mp hh
    have h3 : g * h * g⁻¹ ∈ U := OpenSubgroup.mem_comap.mp h2
    have h4 : (τ g)⁻¹ * σ g * τ h * ((τ g)⁻¹ * σ g)⁻¹ = τ h :=
      conj_inv_mul_eq_of_eq σ τ (hστ h h1) (hστ _ h3)
    simp only [map_mul, map_inv]
    exact mul_inv_eq_one.mpr h4
  exact (inferInstance : N.Normal).mem_comm hN

/-- **Equality of local sections descends** (draft Lemma 8.2, `lem:graph`, cutjoint.tex
l.167–168: "Equality of local sections descends by the same centralizer argument"; l.141–144: the
geometric centralizer of an abelian section "is zero over … a finite extension of a local field,
by finiteness of rational torsion"). Let `Z` be a mark, with maximal domain, at a finite place `w`
of `E` for a section `s`. Suppose that `s` and `fE` agree modulo `closure ⁅Δ, Δ⁆` on the image of
an open subgroup `U` of `G_{E_w}`. Then they agree modulo `closure ⁅Δ, Δ⁆` on the image of all of
`G_{E_w}`.

Proof sketch. As `Z` has maximal domain, two elements of the decomposition group of `Z.W` that
act alike through `Z.r` differ by an element of the inertia group of a place of `Ω_{FE}` over a
place of `FE/E`, or are equal if `Z.W = Ω_{FE}`. So they are equal in `π₁`. Hence `s` is
multiplicative on the image of `G_{E_w}`, and by `Z.on_constants` it lies over the restriction to
`Ē`. For `g ∈ G_{E_w}`, the geometric element `a = fE(g)⁻¹ s(g)` then commutes modulo
`closure ⁅Δ, Δ⁆` with `fE(h)` for every `h` in the open subgroup `U ∩ g⁻¹ U g`, as in
`conj_eq_of_conj_on_normal`. The geometric kernel modulo `closure ⁅Δ, Δ⁆` is the Tate module
`T̂ J` of the Jacobian, on which `fE(h)` acts through `h`. Moreover `(T̂ J)^{G_M} = 0` for every
finite extension `M` of `E_w`, since `J(M)` has finite torsion (compare
`eq_zero_of_compatible_tower_completion`). So `a ∈ closure ⁅Δ, Δ⁆`. Nothing depends on
the residue characteristic.

This needs further decomposition. -/
theorem _root_.SectionConjecture.MarkedPlace.mul_inv_mem_of_openSubgroup (ci : ClassicalInputs)
    (hFE : IsCurveFunctionField E FE) (hg : 2 ≤ genus E FE)
    {fE : GK E FE → Pi1 E FE} (hres : ∀ g, pi1Res E FE (fE g) = g)
    (hab : ∀ g h, fE (g * h) * (fE g * fE h)⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    {φE : AlgebraicClosure E ≃ₐ[E] Kbar E FE} {s : GK E FE → Pi1 E FE}
    {w : HeightOneSpectrum (𝓞 E)} (Z : MarkedPlace φE s (SAV.Place.finite w))
    (hZ : Z.HasMaximalDomain) (U : OpenSubgroup (SAV.GK (SAV.Place.finite w).Completion))
    (hU : ∀ g ∈ U, s (φE.autCongr (((SAV.Place.finite w).lift E).res g)) *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure)
    (g : SAV.GK (SAV.Place.finite w).Completion) :
    s (φE.autCongr (((SAV.Place.finite w).lift E).res g)) *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res g)))⁻¹ ∈
      (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure := by
  have _ := ci
  have _ := hg
  let N := (⁅(pi1Res E FE).ker, (pi1Res E FE).ker⁆ : Subgroup (Pi1 E FE)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hS (γ δ : SAV.GK (SAV.Place.finite w).Completion) :
      s (φE.autCongr (((SAV.Place.finite w).lift E).res (γ * δ))) *
        (s (φE.autCongr (((SAV.Place.finite w).lift E).res γ)) *
          s (φE.autCongr (((SAV.Place.finite w).lift E).res δ)))⁻¹ ∈ N := by
    rw [Z.local_mul hFE hZ γ δ, mul_inv_cancel]
    exact N.one_mem
  have hT (γ δ : SAV.GK (SAV.Place.finite w).Completion) :
      fE (φE.autCongr (((SAV.Place.finite w).lift E).res (γ * δ))) *
        (fE (φE.autCongr (((SAV.Place.finite w).lift E).res γ)) *
          fE (φE.autCongr (((SAV.Place.finite w).lift E).res δ)))⁻¹ ∈ N := by
    have hρ : φE.autCongr (((SAV.Place.finite w).lift E).res (γ * δ)) =
        φE.autCongr (((SAV.Place.finite w).lift E).res γ) *
          φE.autCongr (((SAV.Place.finite w).lift E).res δ) := by
      rw [map_mul, map_mul]
    rw [hρ]
    exact hab _ _
  exact mul_inv_mem_of_centralizer (pi1Res E FE) N
    (fun γ ↦ s (φE.autCongr (((SAV.Place.finite w).lift E).res γ)))
    (fun γ ↦ fE (φE.autCongr (((SAV.Place.finite w).lift E).res γ)))
    (fun γ ↦ (Z.local_res γ).trans (hres _).symm) hS hT
    (fun V _ ha hc ↦ local_mem_closure_commutator hFE fE hres φE w V ha hc) U hU g

end SectionConjecture.PartI
