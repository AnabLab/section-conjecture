import SectionConjecture.PartI.BoundedModelInduction
import SectionConjecture.PartI.CochainCoordinates
import SectionConjecture.PartI.LevelModules

/-!
# The twisted cochain complex as a complex of natural operators

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–235). The group `G` acts on the free
module `Rᵈ` over `R = ℤ_p[[Γ]]` through the matrices `A(g) · φ(g)`. With coefficients in any
topological left `R`-module `M`, the inhomogeneous continuous cochains of `G` with values in `Mᵈ`
are the continuous functions on `Gᵐ × {1, …, d}` with values in `M`, and their differentials are
natural operators in `M`. Two empty positions in front make every degree an interior position.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology
open TauCeti.completedGroupAlgebra (of proj)

variable {p : ℕ} [Fact p.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {d : ℕ}

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

section Matrix

variable (φ : G →ₜ* Γ) (A : G →* Matrix (Fin d) (Fin d) ℤ_[p])

/-- The matrices `A(g) · φ(g)` over `ℤ_p[[Γ]]` of the twisted action. -/
def coefMat : G →* Matrix (Fin d) (Fin d) (completedGroupAlgebra ℤ_[p] Γ) where
  toFun g := fun i j ↦ A g i j • of ℤ_[p] Γ (φ g)
  map_one' := by
    funext i j
    simp only [map_one, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' g h := by
    funext i k
    change (A (g * h)) i k • of ℤ_[p] Γ (φ (g * h)) =
      ∑ j, (A g i j • of ℤ_[p] Γ (φ g)) * (A h j k • of ℤ_[p] Γ (φ h))
    rw [map_mul, Matrix.mul_apply, Finset.sum_smul, map_mul, map_mul]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_mul_smul_comm _ _ _ _).symm

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem coefMat_apply (g : G) (i j : Fin d) : coefMat φ A g i j = A g i j • of ℤ_[p] Γ (φ g) :=
  rfl

omit [IsTopologicalGroup G] [CompactSpace Γ] in
theorem continuous_coefMat (hA : Continuous A) : Continuous (coefMat (p := p) φ A) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).smul
      ((completedGroupAlgebra.continuous_of ℤ_[p] Γ).comp φ.continuous)

end Matrix

variable (c : G →* Matrix (Fin d) (Fin d) (completedGroupAlgebra ℤ_[p] Γ)) (M : Type)
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [Module (completedGroupAlgebra ℤ_[p] Γ) M] [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M]

/-- The action of `g` on `Mᵈ` through the matrix `c(g)`. -/
def actFun (g : G) (v : Fin d → M) : Fin d → M := fun i ↦ ∑ j, c g i j • v j

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M] in
theorem actFun_apply (g : G) (v : Fin d → M) (i : Fin d) : actFun c M g v i = ∑ j, c g i j • v j :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M] in
theorem actFun_add (g : G) (v w : Fin d → M) :
    actFun c M g (v + w) = actFun c M g v + actFun c M g w := by
  funext i
  simp [actFun, smul_add, Finset.sum_add_distrib]

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M] in
theorem actFun_zero (g : G) : actFun c M g 0 = 0 := by
  funext i
  simp [actFun]

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [IsTopologicalAddGroup M] [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M] in
theorem actFun_map {N : Type} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
    [Module Λ N] [ContinuousSMul Λ N] (f : M →L[Λ] N) (g : G) (v : Fin d → M) :
    (fun i ↦ f (actFun c M g v i)) = actFun c N g fun i ↦ f (v i) := by
  funext i
  simp [actFun]

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem continuous_actFun (hc : Continuous c) :
    Continuous fun x : G × (Fin d → M) ↦ actFun c M x.1 x.2 :=
  continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp (hc.comp continuous_fst))).smul
      ((continuous_apply j).comp continuous_snd)

/-- The action of `g` on `Mᵈ`, as a continuous additive map. -/
def actL (hc : Continuous c) (g : G) : (Fin d → M) →L[ℤ] (Fin d → M) where
  toFun := actFun c M g
  map_add' := actFun_add c M g
  map_smul' n v := by
    funext i
    simp [actFun, Finset.smul_sum, smul_comm (n : ℤ)]
  cont := (continuous_actFun c M hc).comp (continuous_const.prodMk continuous_id)

/-- The representation of `G` on `Mᵈ` through `c`, as a topological representation over `ℤ`. -/
def actRep (hc : Continuous c) : TopRep.{0} ℤ G :=
  TopRep.of (X := Fin d → M) (ContRepresentation.ofMonoidHom {
    toFun := actL c M hc
    map_one' := by
      refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
      change ∑ j, c 1 i j • v j = v i
      simp [Matrix.one_apply]
    map_mul' := by
      intro g h
      refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
      change ∑ k, c (g * h) i k • v k = ∑ j, c g i j • ∑ k, c h j k • v k
      simp only [map_mul, Matrix.mul_apply, Finset.sum_smul, mul_smul, Finset.smul_sum]
      rw [Finset.sum_comm] })

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem actRep_ρ (hc : Continuous c) (g : G) (v : Fin d → M) :
    (actRep c M hc).ρ g v = actFun c M g v := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem continuous_actRep (hc : Continuous c) :
    Continuous fun x : G × actRep c M hc ↦ (actRep c M hc).ρ x.1 x.2 :=
  continuous_actFun c M hc

section Spaces

variable (G d)

/-- The index spaces: two empty positions, then `Gᵐ × {1, …, d}` in position `m + 2`. -/
def Xsp : ℕ → Type
  | 0 => Empty
  | 1 => Empty
  | m + 2 => Pw G m × Fin d

instance : ∀ n, TopologicalSpace (Xsp G d n)
  | 0 => inferInstanceAs (TopologicalSpace Empty)
  | 1 => inferInstanceAs (TopologicalSpace Empty)
  | m + 2 => inferInstanceAs (TopologicalSpace (Pw G m × Fin d))

instance [CompactSpace G] : ∀ n, CompactSpace (Xsp G d n)
  | 0 => inferInstanceAs (CompactSpace Empty)
  | 1 => inferInstanceAs (CompactSpace Empty)
  | m + 2 => inferInstanceAs (CompactSpace (Pw G m × Fin d))

end Spaces

variable {M}

/-- A function on `Gᵐ × {1, …, d}` as a function on `Gᵐ` with values in `Mᵈ`. -/
def curryC {m : ℕ} (f : C(Pw G m × Fin d, M)) : Pw G m → Fin d → M := fun s i ↦ f (s, i)

omit [Group G] [IsTopologicalGroup G] [AddCommGroup M] [IsTopologicalAddGroup M] in
theorem continuous_curryC {m : ℕ} (f : C(Pw G m × Fin d, M)) : Continuous (curryC f) :=
  continuous_pi fun _ ↦ f.continuous.comp (continuous_id.prodMk continuous_const)

/-- A continuous function on `Gᵐ` with values in `Mᵈ` as a function on `Gᵐ × {1, …, d}`. -/
def uncurryC {m : ℕ} (h : Pw G m → Fin d → M) (hh : Continuous h) : C(Pw G m × Fin d, M) :=
  ⟨fun x ↦ h x.1 x.2, continuous_prod_of_discrete_right.mpr fun i ↦
    (continuous_apply i).comp hh⟩

omit [Group G] [IsTopologicalGroup G] [AddCommGroup M] [IsTopologicalAddGroup M] in
@[simp] theorem uncurryC_apply {m : ℕ} (h : Pw G m → Fin d → M) (hh : Continuous h)
    (x : Pw G m × Fin d) : uncurryC h hh x = h x.1 x.2 := rfl

omit [Group G] [IsTopologicalGroup G] [AddCommGroup M] [IsTopologicalAddGroup M] in
@[simp] theorem curryC_uncurryC {m : ℕ} (h : Pw G m → Fin d → M) (hh : Continuous h) :
    curryC (uncurryC h hh) = h := rfl

omit [Group G] [IsTopologicalGroup G] [AddCommGroup M] [IsTopologicalAddGroup M] in
theorem uncurryC_curryC {m : ℕ} (f : C(Pw G m × Fin d, M)) :
    uncurryC (curryC f) (continuous_curryC f) = f := rfl

variable (M)

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [TopologicalSpace M] [IsTopologicalAddGroup M]
  [ContinuousSMul (completedGroupAlgebra ℤ_[p] Γ) M] in
theorem diffF_actFun_zero (m : ℕ) (s : Pw G (m + 1)) :
    diffF (actFun c M) m (fun _ ↦ 0) s = 0 := by
  have := diffF_map (a := actFun c M) (b := actFun c M) (0 : (Fin d → M) →+ (Fin d → M))
    (fun g v ↦ (actFun_zero c M g).symm) m (fun _ ↦ 0) s
  simpa using this

variable (hc : Continuous c)

/-- The differential of the inhomogeneous cochains with values in `Mᵈ`, natural in `M`. -/
def diffOp (m : ℕ) : NatOp Λ (Pw G m × Fin d) (Pw G (m + 1) × Fin d) where
  app M _ _ _ _ _ :=
    { toFun f := uncurryC (diffF (actFun c M) m (curryC f))
        (continuous_diffF (continuous_actFun c M hc) m (continuous_curryC f))
      map_zero' := by
        ext x
        exact congrFun (diffF_actFun_zero c M m x.1) x.2
      map_add' f f' := by
        ext x
        exact congrFun (diffF_add (actFun_add c M) m (curryC f) (curryC f') x.1) x.2 }
  app_post {M N} _ _ _ _ _ _ _ _ _ _ f h := by
    ext x
    have := diffF_map (a := actFun c M) (b := actFun c N) (f.toLinearMap.toAddMonoidHom.compLeft
      (Fin d)) (fun g v ↦ actFun_map c M f g v) m (curryC h) x.1
    exact congrFun this x.2

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem diffOp_app (m : ℕ) (f : C(Pw G m × Fin d, M)) (x : Pw G (m + 1) × Fin d) :
    (diffOp c hc m).app M f x = diffF (actFun c M) m (curryC f) x.1 x.2 := rfl

/-- The twisted cochain complex as natural operators, with two empty positions in front. -/
def cochainOp : (n : ℕ) → NatOp Λ (Xsp G d n) (Xsp G d (n + 1))
  | 0 => NatOp.zero
  | 1 => NatOp.zero
  | m + 2 => diffOp c hc m

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem isComplex_cochainOp : ∀ n, IsComplex (cochainOp c hc n) (cochainOp c hc (n + 1))
  | 0 => fun _ _ _ _ _ _ _ ↦ by simp [cochainOp]
  | 1 => fun _ _ _ _ _ _ _ ↦ by simp [cochainOp]
  | m + 2 => fun M _ _ _ _ _ f ↦ by
    ext x
    change diffF (actFun c M) (m + 1) (diffF (actFun c M) m (curryC f)) x.1 x.2 = 0
    have := diffF_diffF (continuous_actRep c M hc) m ⟨curryC f, continuous_curryC f⟩
    exact congrFun (congrFun this x.1) x.2

end SectionConjecture.PartI.BoundedModel
