import SectionConjecture.PartI.TwistedCochainOperators
import SectionConjecture.Standard.GlobalGaloisCohomology

/-!
# The bounded finite free model of the twisted cochains

Draft §5, Lemma 5.2 (`lem:approx`, splitglobal.tex l.219–251). Bounded finite `p`-primary
cohomology of `G` makes the twisted cochain complex with coefficients in `𝔽_p` have finitely
many classes in each degree and none in high degrees. The general construction of
`BoundedModelInduction` then gives a finite free model around each degree.
-/

noncomputable section

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology
open TauCeti.completedGroupAlgebra (of proj)

section Classes

variable {k G : Type} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] (X : TopRep.{0} k G)

/-- Finitely many cocycles represent all classes of a finite cohomology group. -/
theorem exists_cocycle_reps (hX : Continuous fun x : G × X ↦ X.ρ x.1 x.2) (m : ℕ)
    [Finite (continuousCohomology m X)] :
    ∃ (a : ℕ) (c : Fin a → cocyclesF X m), ∀ h : cocyclesF X m, ∃ j,
      cocycleClass hX m (h - c j) = 0 := by
  let e := Finite.equivFin (continuousCohomology m X)
  have hs := cocycleClass_surjective hX m
  refine ⟨_, fun j ↦ (hs (e.symm j)).choose, fun h ↦ ⟨e (cocycleClass hX m h), ?_⟩⟩
  rw [map_sub, (hs _).choose_spec, Equiv.symm_apply_apply, sub_self]

end Classes

variable {p : ℕ} [Fact p.Prime] {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] {d : ℕ}

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

variable (c : G →* Matrix (Fin d) (Fin d) (completedGroupAlgebra ℤ_[p] Γ)) (hc : Continuous c)

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem isFiniteDiscreteRep_actRep :
    Standard.IsFiniteDiscreteRep (actRep c (Kp p Γ) hc) :=
  ⟨inferInstanceAs (Finite (Fin d → Kp p Γ)), inferInstanceAs (DiscreteTopology (Fin d → Kp p Γ)),
    continuous_actRep c (Kp p Γ) hc⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem card_actRep : Nat.card (actRep c (Kp p Γ) hc) = p ^ d := by
  change Nat.card (Fin d → ZMod p) = p ^ d
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

variable [LocallyCompactSpace G]

/-- A cochain with values in `𝔽_pᵈ` killed by the differential, as a cocycle. -/
def toCocycle {m : ℕ} (x : C(Pw G m × Fin d, Kp p Γ))
    (hx : (diffOp c hc m).app (Kp p Γ) x = 0) : cocyclesF (actRep c (Kp p Γ) hc) m :=
  ⟨⟨curryC x, continuous_curryC x⟩, funext fun s ↦ funext fun i ↦ DFunLike.congr_fun hx (s, i)⟩

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- **Finitely many classes** with coefficients in `𝔽_p`, at every position. -/
theorem finiteClasses_cochainOp
    (hfin : ∀ m, Finite (continuousCohomology m (actRep c (Kp p Γ) hc))) :
    ∀ n, FiniteClasses (cochainOp c hc n) (cochainOp c hc (n + 1)) (Kp p Γ)
  | 0 => ⟨1, fun _ ↦ 0, fun x _ ↦ ⟨0, 0, ContinuousMap.ext fun s ↦ Empty.elim s⟩⟩
  | m + 1 => by
    obtain ⟨a, r, hr⟩ := exists_cocycle_reps _ (continuous_actRep c (Kp p Γ) hc) m
    refine ⟨a, fun j ↦ uncurryC (r j).1 (r j).1.continuous, fun x hx ↦ ?_⟩
    obtain ⟨j, hj⟩ := hr (toCocycle c hc x hx)
    refine ⟨j, ?_⟩
    cases m with
    | zero =>
      rw [cocycleClass_zero_eq_zero_iff] at hj
      refine ⟨0, ContinuousMap.ext fun s ↦ ?_⟩
      have := congrArg (fun h : cocyclesF (actRep c (Kp p Γ) hc) 0 ↦ h.1 s.1 s.2) hj
      change x s - (r j).1 s.1 s.2 = 0 at this
      change x s = (r j).1 s.1 s.2 + 0
      rw [add_zero, ← sub_eq_zero, this]
    | succ m =>
      rw [cocycleClass_succ_eq_zero_iff] at hj
      obtain ⟨h', hh'⟩ := hj
      refine ⟨uncurryC h' h'.continuous, ContinuousMap.ext fun s ↦ ?_⟩
      have := congrFun (congrFun hh' s.1) s.2
      change diffF (actFun c (Kp p Γ)) m h' s.1 s.2 = x s - (r j).1 s.1 s.2 at this
      change x s = (r j).1 s.1 s.2 + diffF (actFun c (Kp p Γ)) m h' s.1 s.2
      rw [this, add_sub_cancel]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- **Vanishing in high degrees** with coefficients in `𝔽_p`. -/
theorem exactOn_cochainOp {b : ℕ}
    (hvan : ∀ m, b < m → Subsingleton (continuousCohomology m (actRep c (Kp p Γ) hc))) (n : ℕ)
    (hn : b + 2 ≤ n) : ExactOn (cochainOp c hc n) (cochainOp c hc (n + 1)) (Kp p Γ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro x hx
  have := hvan (m + 1) (by omega)
  have hj := Subsingleton.elim (cocycleClass (continuous_actRep c (Kp p Γ) hc) (m + 1)
    (toCocycle c hc (m := m + 1) x hx)) 0
  rw [cocycleClass_succ_eq_zero_iff] at hj
  obtain ⟨h', hh'⟩ := hj
  refine ⟨uncurryC h' h'.continuous, ContinuousMap.ext fun s ↦ ?_⟩
  exact congrFun (congrFun hh' s.1) s.2

/-- **The finite free model of the twisted cochains** around position `n`. -/
theorem hasModel_cochainOp (hs : HasSimple Λ p (Kp p Γ)) (hR : IsGood Λ p Λ)
    (hfin : ∀ m, Finite (continuousCohomology m (actRep c (Kp p Γ) hc))) {b : ℕ}
    (hvan : ∀ m, b < m → Subsingleton (continuousCohomology m (actRep c (Kp p Γ) hc))) (n : ℕ) :
    HasModel (cochainOp c hc) p n :=
  exists_hasModel (isComplex_cochainOp c hc) hs hR residueL residueL_surjective
    (finiteClasses_cochainOp c hc hfin) ⟨b + 2, exactOn_cochainOp c hc hvan⟩ n

end SectionConjecture.PartI.BoundedModel

namespace SectionConjecture.PartI.BoundedModel

open TauCeti Topology

variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ]

local notation "Λ" => completedGroupAlgebra ℤ_[p] Γ

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem levScal_one (N : OpenNormalSubgroup Γ) :
    levScal (p := p) N 1 = ContinuousLinearMap.id Λ (LevQ p N) :=
  ContinuousLinearMap.ext fun μ ↦ one_smul ℚ_[p] μ

/-- **Rationalization at a finite level** (draft §5, Lemma 5.2, splitglobal.tex l.249–251): a
lifting property for all good modules holds for `ℚ_p[Γ/N]`, through the lattice `ℤ_p[Γ/N]`. -/
theorem LiftOn.levQ {X₀ X₁ X₂ Y : Type} [TopologicalSpace X₀] [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y] [CompactSpace X₁]
    {T₀ : NatOp Λ X₀ Y} {F : NatOp Λ X₁ Y} {T₁ : NatOp Λ X₁ X₂}
    (h : ∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
      [Module Λ M] [ContinuousSMul Λ M], IsGood Λ p M → LiftOn T₀ F T₁ M)
    (N : OpenNormalSubgroup Γ) : LiftOn T₀ F T₁ (LevQ p N) := by
  refine LiftOn.of_lattice (levIncl N) (isOpenEmbedding_levIncl N) (levScal N (p : ℚ_[p]))
    (levScal N (p : ℚ_[p])⁻¹) ?_ (fun z ↦ ⟨_, (levScal_levIncl N z).symm⟩)
    (exists_levScal_pow_mem_range N) (h _ (isGood_levZ N))
  rw [levScal_comp, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
    levScal_one]

/-- **The model at every finite level** (draft §5, Lemma 5.2, splitglobal.tex l.236–251): a
finite free model for all good coefficients stays a model with coefficients in `ℚ_p[Γ/N]`. -/
theorem HasModel.levQ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] [∀ n, CompactSpace (X n)]
    {D : (n : ℕ) → NatOp Λ (X n) (X (n + 1))} {n : ℕ} (h : HasModel D p n) :
    ∃ (a b r : ℕ) (B : Fin a → C(Fin b, Λ)) (C : Fin b → C(Fin r, Λ))
      (e : Fin a → C(X (n + 1), Λ)) (e' : Fin b → C(X (n + 2), Λ)),
      IsComplex (cone (D n) e B) (cone (D (n + 1)) e' C) ∧
      (∀ (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [Module Λ M]
        [ContinuousSMul Λ M] (w : C(Fin b, M)), lin C w = 0 → (D (n + 2)).app M (lin e' w) = 0) ∧
      ∀ N : OpenNormalSubgroup Γ,
        ExactOn (cone (D n) e B) (cone (D (n + 1)) e' C) (LevQ p N) ∧
        ∀ x : C(X (n + 2), LevQ p N), (D (n + 2)).app _ x = 0 →
          ∃ y, (cone (D (n + 1)) e' C).app _ y = glue x 0 := by
  obtain ⟨a, b, r, B, C, e, e', hcx, hex, hz⟩ := h
  refine ⟨a, b, r, B, C, e, e', hcx, hz, fun N ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · exact liftOn_id_iff.mp (LiftOn.levQ (fun M _ _ _ _ _ hM ↦ liftOn_id_iff.mpr (hex M hM).1) N)
  · exact LiftOn.levQ (F := NatOp.id.intoSum NatOp.zero) (T₁ := D (n + 2))
      (fun M _ _ _ _ _ hM x hx ↦ (hex M hM).2 x hx) N x hx

end SectionConjecture.PartI.BoundedModel
