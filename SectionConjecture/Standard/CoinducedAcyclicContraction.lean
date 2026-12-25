import Mathlib.RepresentationTheory.Homological.ContCohomology.Basic
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.RepresentationTheory.Homological.ContCohomology.Resolution
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# A contracting homotopy for the coinduced module along an equivariant retraction

Let `j : N →* G` be a homomorphism of locally compact groups, `X` a topological representation of
`G`, and `w : G → N` a continuous map with `w (j n * y) = n * w y`. Then the restriction to `N` of
the coinduced module `C(G, X)` (`TopRep.res j X.coind₁`) has no continuous cohomology in positive
degrees (`CoindContraction.subsingleton_continuousCohomology`).

Write `L m` for level `m` of Mathlib's coinduced resolution of `Y = TopRep.res j X.coind₁`, so that
`L 0 = C(G, X)` and `L (m + 1) = C(N, L m)`. The operator `contraction m : L (m + 1) → L m` is
`(K F) x₁ ⋯ xₘ y = F (w y) x₁ ⋯ xₘ y`, defined by the recursion `(K F) x = K (a ↦ F a x)`.
* It is `N`-equivariant (`contraction_ρ`), by the equivariance of `w`.
* Evaluation at `y` in the innermost factor (`ev y`) is a chain map to the coinduced resolution
  of `X` restricted to `N` (`ev_d`), the family of all `ev y` is jointly injective
  (`eq_of_forall_ev_eq`), and `ev y ∘ K = (· (w y)) ∘ ev y` (`ev_contraction`). Evaluation at the
  point `w y` contracts the resolution (`TopRep.hom_d_succ_apply_apply`), so `d (K F) = F` for
  every cocycle `F` (`d_contraction_of_d_eq_zero`).
So every homogeneous cocycle of positive degree is the coboundary of the invariant cochain `K F`.
The operator `K` is continuous since uncurrying is, which uses the local compactness of `N`
and `G`.
-/

noncomputable section

namespace SectionConjecture.Standard.CoindContraction

open CategoryTheory TopRep

universe u

variable {k : Type*} [Ring k] [TopologicalSpace k]
  {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {N : Type u} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  (j : N →* G) (X : TopRep.{u} k G)

/-- The restriction to `N` of the coinduced module `C(G, X)`. -/
local notation "𝒴" => TopRep.res j X.coind₁

/-- The restriction of `X` to `N`. -/
local notation "𝒯" => TopRep.res j X

/-! ### Evaluation in the innermost factor -/

/-- **Evaluation at `y` in the innermost factor** `C(G, X)` of every level of the coinduced
resolution of `C(G, X)`: `ev y 0 f = f y` and `ev y (m + 1) F x = ev y m (F x)`. -/
def ev (y : G) : (m : ℕ) → (resolutionX 𝒴 m).V →L[k] (resolutionX 𝒯 m).V
  | 0 =>
    { toFun := fun f ↦ (f : C(G, X.V)) y
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_eval_const y }
  | m + 1 => ContinuousLinearMap.compLeftContinuous k N (ev y m)

variable {j X}

theorem ev_zero_apply (y : G) (f : (resolutionX 𝒴 0).V) :
    ev j X y 0 f = (f : C(G, X.V)) y :=
  rfl

theorem ev_succ_apply (y : G) (m : ℕ) (F : (resolutionX 𝒴 (m + 1)).V) (x : N) :
    ev j X y (m + 1) F x = ev j X y m (F x) :=
  rfl

/-- **Evaluation is a chain map** from the coinduced resolution of `C(G, X)` to that of `X`. -/
theorem ev_d (y : G) : ∀ (m : ℕ) (F : (resolutionX 𝒴 m).V),
    ev j X y (m + 1) ((d 𝒴 m).hom F) = (d 𝒯 m).hom (ev j X y m F)
  | 0, _ => ContinuousMap.ext fun _ ↦ rfl
  | m + 1, F => ContinuousMap.ext fun x ↦ by
    rw [ev_succ_apply, TopRep.hom_d_succ_apply_apply, map_sub, ev_d y m,
      TopRep.hom_d_succ_apply_apply, ev_succ_apply]

/-- The evaluations at all points of `G` are jointly injective. -/
theorem eq_of_forall_ev_eq : ∀ (m : ℕ) {F F' : (resolutionX 𝒴 m).V},
    (∀ y, ev j X y m F = ev j X y m F') → F = F'
  | 0, _, _, h => ContinuousMap.ext h
  | m + 1, _, _, h => ContinuousMap.ext fun x ↦
    eq_of_forall_ev_eq m fun y ↦ DFunLike.congr_fun (h y) x

/-! ### The contraction -/

section Swap

variable {M : Type*} [TopologicalSpace M] [LocallyCompactSpace M]

/-- Exchanging the two outer arguments, `F ↦ (x ↦ (a ↦ F a x))`, as a continuous map. -/
def swapArgs (Z : Type*) [TopologicalSpace Z] : C(C(M, C(M, Z)), C(M, C(M, Z))) :=
  ⟨fun F ↦ ((ContinuousMap.uncurry F).comp ContinuousMap.prodSwap).curry,
    ContinuousMap.continuous_curry.comp
      ((ContinuousMap.continuous_precomp _).comp ContinuousMap.continuous_uncurry)⟩

theorem swapArgs_apply_apply {Z : Type*} [TopologicalSpace Z] (F : C(M, C(M, Z))) (x a : M) :
    swapArgs Z F x a = F a x :=
  rfl

end Swap

variable [LocallyCompactSpace G] [LocallyCompactSpace N]

variable (j X) in
/-- **The contraction** `L (m + 1) → L m`, `(K F) x₁ ⋯ xₘ y = F (w y) x₁ ⋯ xₘ y`:
`(K F) y = F (w y) y` on `L 1 = C(N, C(G, X))`, and `(K F) x = K (a ↦ F a x)`. -/
def contraction {w : G → N} (hw : Continuous w) :
    (m : ℕ) → C((resolutionX 𝒴 (m + 1)).V, (resolutionX 𝒴 m).V)
  | 0 =>
    ⟨fun F ↦ (ContinuousMap.uncurry (F : C(N, C(G, X.V)))).comp
        ⟨fun y ↦ (w y, y), hw.prodMk continuous_id⟩,
      (ContinuousMap.continuous_precomp _).comp ContinuousMap.continuous_uncurry⟩
  | m + 1 =>
    ⟨fun F ↦ (contraction hw m).comp
        (swapArgs (resolutionX 𝒴 m).V (F : C(N, C(N, (resolutionX 𝒴 m).V)))),
      (ContinuousMap.continuous_postcomp _).comp (swapArgs _).continuous⟩

variable {w : G → N} (hw : Continuous w)

theorem contraction_zero_apply (F : (resolutionX 𝒴 1).V) (y : G) :
    contraction j X hw 0 F y = (F (w y) : C(G, X.V)) y :=
  rfl

theorem contraction_succ_apply (m : ℕ) (F : (resolutionX 𝒴 (m + 2)).V) (x : N) :
    contraction j X hw (m + 1) F x =
      contraction j X hw m (swapArgs (resolutionX 𝒴 m).V F x) :=
  rfl

/-- Evaluating the contraction at `y` is evaluating at `y`, then at the point `w y`. -/
theorem ev_contraction (y : G) : ∀ (m : ℕ) (F : (resolutionX 𝒴 (m + 1)).V),
    ev j X y m (contraction j X hw m F) = ev j X y (m + 1) F (w y)
  | 0, _ => rfl
  | m + 1, F => ContinuousMap.ext fun x ↦ by
    rw [ev_succ_apply, contraction_succ_apply, ev_contraction y m]
    rfl

/-- **The contraction inverts the differential on cocycles**: `d (K F) = F` if `d F = 0`. -/
theorem d_contraction_of_d_eq_zero (m : ℕ) {F : (resolutionX 𝒴 (m + 1)).V}
    (hF : (d 𝒴 (m + 1)).hom F = 0) : (d 𝒴 m).hom (contraction j X hw m F) = F := by
  refine eq_of_forall_ev_eq (m + 1) fun y ↦ ?_
  rw [ev_d, ev_contraction]
  -- evaluation at the point `w y` contracts the coinduced resolution of `X`
  have h := TopRep.hom_d_succ_apply_apply 𝒯 m (ev j X y (m + 1) F) (w y)
  rw [← ev_d, hF, map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

variable (hwj : ∀ (n : N) (y : G), w (j n * y) = n * w y)
include hw hwj

/-- **The contraction is `N`-equivariant**, by the equivariance of `w`. -/
theorem contraction_ρ : ∀ (m : ℕ) (g : N) (F : (resolutionX 𝒴 (m + 1)).V),
    contraction j X hw m ((resolutionX 𝒴 (m + 1)).ρ g F) =
      (resolutionX 𝒴 m).ρ g (contraction j X hw m F)
  | 0, g, F => ContinuousMap.ext fun y ↦ by
    change X.ρ (j g) ((F (g⁻¹ * w y) : C(G, X.V)) ((j g)⁻¹ * y)) =
      X.ρ (j g) ((F (w ((j g)⁻¹ * y)) : C(G, X.V)) ((j g)⁻¹ * y))
    rw [← map_inv, hwj]
  | m + 1, g, F => ContinuousMap.ext fun x ↦ by
    have hs : swapArgs (resolutionX 𝒴 m).V ((resolutionX 𝒴 (m + 2)).ρ g F) x =
        (resolutionX 𝒴 (m + 1)).ρ g (swapArgs (resolutionX 𝒴 m).V F (g⁻¹ * x)) :=
      ContinuousMap.ext fun _ ↦ rfl
    rw [contraction_succ_apply, hs, contraction_ρ m, TopRep.resolutionX_succ_ρ_apply_apply,
      contraction_succ_apply]

/-- **`C(G, X)` restricted to `N` is acyclic**: given a continuous `w : G → N` with
`w (j n * y) = n * w y`, the continuous cohomology `Hⁿ⁺¹(N, C(G, X))` vanishes. A cocycle `F` is
the coboundary of the invariant cochain `contraction F`. -/
theorem subsingleton_continuousCohomology (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) 𝒴) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.homologyπ_surjective (homogeneousCochains 𝒴) (n + 1) c
  rw [HomologicalComplex.homologyπ_eq_zero_iff _ _ (CochainComplex.prev_nat_succ n)]
  have hF : (d 𝒴 (n + 2)).hom (Subtype.val ((homogeneousCochains 𝒴).iCycles (n + 1) z)) = 0 := by
    have h : ((homogeneousCochains 𝒴).d (n + 1) (n + 2)).hom
        ((homogeneousCochains 𝒴).iCycles (n + 1) z) = 0 :=
      ConcreteCategory.congr_hom ((homogeneousCochains 𝒴).iCycles_d (n + 1) (n + 2)) z
    have h' := congrArg Subtype.val h
    rwa [homogeneousCochains.d_apply, Submodule.coe_zero] at h'
  refine ⟨⟨contraction j X hw (n + 1) (Subtype.val ((homogeneousCochains 𝒴).iCycles (n + 1) z)),
    fun g ↦ ?_⟩, ?_⟩
  · rw [← contraction_ρ hw hwj, ((homogeneousCochains 𝒴).iCycles (n + 1) z).2 g]
  refine (homogeneousCochains 𝒴).iCycles_injective (n + 1) ?_
  refine (ConcreteCategory.congr_hom ((homogeneousCochains 𝒴).toCycles_i n (n + 1)) _).trans ?_
  refine Subtype.ext ?_
  rw [homogeneousCochains.d_apply]
  exact d_contraction_of_d_eq_zero hw (n + 1) hF

end SectionConjecture.Standard.CoindContraction
