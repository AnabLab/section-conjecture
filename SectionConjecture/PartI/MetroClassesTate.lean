import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.LocalKummer
import SectionConjecture.Standard.ContinuousCocycles
import SectionConjecture.Standard.CocycleRepresentatives

/-!
# The classes `c_n` in `H¹(K, T_pJ_n)`

Draft §5, splitglobal.tex l.156–183, for step G3 (#704). The classes of `MetroClassesLim.lean` are
compatible systems `y = (y_m)_m` of edge classes `y_m ∈ H¹(Π/Δ, V_m)`, where
`V_m = H¹(Δ, ℤ/p^m[T/p^n](1))`. A comparison `LevelComparison` (`MetroComparison.lean`) identifies
`V_m` with `J_n[p^m]`, and "with this `c_n ∈ H¹(G_{K,S}, T_pJ_n)`" (l.166). Here this sentence is
made precise: `c ∈ H¹(Gal(K̄/K), T_pJ_n)` **is the class of `y`** if it reduces modulo `p^m` to the
inflation of `y_m`, transported by the comparison, for every `m`. The same is done for the local
comparison `LocalLevelComparison` (`MetroComparisonLocal.lean`), with `H¹(k, T_pJ'_n)` and
`H¹(k, T_pJ_{C_n})` (l.174–183). These are the groups of the Kummer maps
(`Standard/LocalKummer.lean`) and of the abstract core of Lemma 5.3 (`Standard/KummerDefect.lean`).

* `IsTateSystemClass g e red c y`: the general form. `c` is the class of a continuous cocycle `z`
  with values in a representation `T` of `Γ`, and each `y_m` is a class over `Q`; the condition is
  that the inflation of `y_m` along `g : Γ → Q` is the class of a cocycle `w` with
  `e_m ∘ w = red_m ∘ z`. Since `e_m` is bijective, `w` is determined by `z`. No inverse limit of
  cohomology groups is formed, so no choice is made.
* `LevelComparison.IsTateClass`: the global case, with `Γ = Gal(K̄/K)` acting on `T_pJ_n(K̄)`
  (`Standard.globalTateRep`), and `g = Gal(K̄/K) → G ≅ Π/Δ`.
* `LocalLevelComparison.IsTateClassC`, `LocalLevelComparison.IsTateClassZ`: the local cases, with
  `Γ = G_k` acting on `T_pJ_{C_n}(k̄)` and `T_pJ'_n(k̄)` (`Standard.tateRep`), and
  `g = G_k ≅ Π_v/Δ`.
* `LevelComparison.existsUnique_isTateClass`, `LocalLevelComparison.existsUnique_isTateClass`:
  every compatible system has exactly one class. Both follow from the general form
  `IsTateSystemClass.existsUnique`, since `T_pJ = lim J[p^m]` with finite levels and surjective
  transitions.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory TauCeti Foundations.HochschildSerre SplitLocal LocalCover Standard
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section General

universe u

variable {Γ Q : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Group Q]
  [TopologicalSpace Q] [IsTopologicalGroup Q]

omit [IsTopologicalGroup Γ] [IsTopologicalGroup Q] in
/-- The action of `Γ` on a discrete `Q`-module through `g : Γ → Q` is jointly continuous. -/
theorem continuous_res_ofDiscreteModule (g : Γ →ₜ* Q) (V : Type u) [AddCommGroup V]
    [TopologicalSpace V] [DiscreteTopology V] [DistribMulAction Q V] [ContinuousSMul Q V] :
    Continuous fun q : Γ × TopRep.res (g : Γ →* Q) (ofDiscreteModule ℤ Q V) ↦
      (TopRep.res (g : Γ →* Q) (ofDiscreteModule ℤ Q V)).ρ q.1 q.2 :=
  (continuous_smul (M := Q) (X := V)).comp ((g.continuous.comp continuous_fst).prodMk
    continuous_snd)

variable {R : Type} [CommRing R] [TopologicalSpace R] (g : Γ →ₜ* Q)
  {V : ℕ → Type u} [∀ m, AddCommGroup (V m)] [∀ m, TopologicalSpace (V m)]
  [∀ m, DiscreteTopology (V m)] [∀ m, DistribMulAction Q (V m)] [∀ m, ContinuousSMul Q (V m)]
  {T : TopRep R Γ} (hT : Continuous fun q : Γ × T ↦ T.ρ q.1 q.2) {M : ℕ → Type}
  [∀ m, AddCommGroup (M m)]

/-- **`c` is the class of the system `y`**: `c ∈ H¹(Γ, T)` is the class of a continuous cocycle `z`
such that, for every `m`, the inflation along `g : Γ → Q` of `y_m ∈ H¹(Q, V_m)` is the class of a
cocycle `w` with `e_m ∘ w = red_m ∘ z`. For `T = T_pJ`, `red_m` the reduction to `J[p^m]` and
`e_m : V_m ≃ J[p^m]` this says that `c` reduces modulo `p^m` to the image of `y_m` (draft §5,
splitglobal.tex l.166: "with this `c_n ∈ H¹(G_{K,S}, T_pJ_n)`"). -/
def IsTateSystemClass (e : ∀ m, V m ≃+ M m) (red : ∀ m, T →+ M m)
    (c : continuousCohomology 1 T) (y : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m))) :
    Prop :=
  ∃ z : contZ1 T, cocycleClass hT z = c ∧ ∀ m, ∃ w : contZ1
      (TopRep.res (g : Γ →* Q) (ofDiscreteModule ℤ Q (V m))),
    cocycleClass (continuous_res_ofDiscreteModule g (V m)) w =
        ContinuousCohomology.map g (𝟙 _) 1 (y m) ∧
      ∀ σ : Γ, e m (w.1 σ) = red m (z.1 σ)

/-- **A compatible system has exactly one class** (degree one of J. Neukirch, A. Schmidt,
K. Wingberg, *Cohomology of number fields*, 2nd ed., Springer, 2008, Cor. 2.7.6). Suppose that
`r_m = e_m⁻¹ ∘ red_m` identifies the compact `T` with `lim_m V_m`, as a group and topologically,
for surjective `Q`-equivariant transitions `φ_m`. Then every system `y` compatible for the `φ_m`
has exactly one class in `H¹(Γ, T)`.

Existence: representatives of the `y_m` are corrected by coboundaries, lifted along `φ_m`, until
they are compatible; their limit is the cocycle. Uniqueness: for two classes, the `t ∈ T` whose
coboundary agrees with their difference modulo the kernel of `r_m` form a decreasing sequence of
nonempty closed sets, so some `t` works for every `m`. -/
theorem IsTateSystemClass.existsUnique [CompactSpace T] (e : ∀ m, V m ≃+ M m)
    (red : ∀ m, T →+ M m)
    (φ : ∀ m, V (m + 1) →+ V m) (hφ : ∀ m (q : Q) (v : V (m + 1)), φ m (q • v) = q • φ m v)
    (hred : ∀ m t, φ m ((e (m + 1)).symm (red (m + 1) t)) = (e m).symm (red m t))
    (hact : ∀ m σ t, (e m).symm (red m (T.ρ σ t)) = g σ • (e m).symm (red m t))
    (hsurj : ∀ m, Function.Surjective (red m))
    (hcont : ∀ m, Continuous fun t ↦ (e m).symm (red m t))
    (hlim : ∀ v : ∀ m, V m, (∀ m, φ m (v (m + 1)) = v m) →
      ∃ t : T, ∀ m, (e m).symm (red m t) = v m)
    (hinj : ∀ t : T, (∀ m, red m t = 0) → t = 0)
    (hcontT : ∀ f : Γ → T, (∀ m, Continuous fun σ ↦ (e m).symm (red m (f σ))) → Continuous f)
    (y : ∀ m, continuousCohomology 1 (ofDiscreteModule ℤ Q (V m)))
    (hy : ∀ m, TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (φ m).toIntLinearMap (hφ m)) 1 (y (m + 1)) = y m) :
    ∃! c, IsTateSystemClass g hT e red c y := by
  have ha (m : ℕ) : Continuous fun x : Q × ofDiscreteModule ℤ Q (V m) ↦
      (ofDiscreteModule ℤ Q (V m)).ρ x.1 x.2 := continuous_smul (M := Q) (X := V m)
  have hext (t t' : T) (h : ∀ m, (e m).symm (red m t) = (e m).symm (red m t')) : t = t' :=
    sub_eq_zero.mp (hinj _ fun m ↦ by rw [map_sub, (e m).symm.injective (h m), sub_self])
  have hlift (m : ℕ) (β : V m) : ∃ β' : V (m + 1), φ m β' = β := by
    obtain ⟨t, ht⟩ := hsurj m (e m β)
    exact ⟨(e (m + 1)).symm (red (m + 1) t), by rw [hred, ht, AddEquiv.symm_apply_apply]⟩
  have hstep (m : ℕ) (c : contZ1 (ofDiscreteModule ℤ Q (V m)))
      (hc : cocycleClass (ha m) c = y m) :
      ∃ c' : contZ1 (ofDiscreteModule ℤ Q (V (m + 1))), cocycleClass (ha (m + 1)) c' = y (m + 1) ∧
        ∀ q, φ m (c'.1 q) = c.1 q := by
    obtain ⟨b, hb⟩ := cocycleClass_surjective (ha (m + 1)) (y (m + 1))
    let Φ := ofDiscreteModuleMap (φ m).toIntLinearMap (hφ m)
    have h1 := map_cocycleClass (ContinuousMonoidHom.id Q) Φ (ha (m + 1)) (ha m) b
    have h2 :
        cocycleClass (ha m) (⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id Q) Φ b⟩ - c) = 0 := by
      rw [map_sub, ← h1, hb, ← TauCeti.ContinuousCohomology.coeffMap_def, hy, hc, sub_self]
    obtain ⟨β, hβ⟩ := coboundary_of_cocycleClass_eq_zero (ha m) _ h2
    let β₀ : V m := β
    obtain ⟨β', hβ'⟩ := hlift m β₀
    refine ⟨b - ⟨_, coboundary_mem_contZ1 (ha (m + 1)) β'⟩, ?_, fun q ↦ ?_⟩
    · have h0 := cocycleClass_coboundary (ha (m + 1)) β'
      rw [map_sub, hb]
      erw [h0]
      exact sub_zero _
    · let bq : V (m + 1) := b.1 q
      let cq : V m := c.1 q
      have h : φ m bq - cq = q • β₀ - β₀ := hβ q
      change φ m (bq - (q • β' - β')) = cq
      rw [map_sub, map_sub, hφ, hβ', ← h]
      abel
  obtain ⟨b0, hb0⟩ := cocycleClass_surjective (ha 0) (y 0)
  let B : ∀ m, {c : contZ1 (ofDiscreteModule ℤ Q (V m)) // cocycleClass (ha m) c = y m} :=
    fun m ↦ Nat.rec (motive := fun m ↦
        {c : contZ1 (ofDiscreteModule ℤ Q (V m)) // cocycleClass (ha m) c = y m})
      ⟨b0, hb0⟩ (fun m c ↦ ⟨(hstep m c.1 c.2).choose, (hstep m c.1 c.2).choose_spec.1⟩) m
  have hB (m : ℕ) (q : Q) : φ m ((B (m + 1)).1.1 q) = (B m).1.1 q :=
    (hstep m (B m).1 (B m).2).choose_spec.2 q
  choose z hz using fun σ : Γ ↦ hlim (fun m ↦ (B m).1.1 (g σ)) (fun m ↦ hB m (g σ))
  have hzc : Continuous z := hcontT z fun m ↦ by
    simp_rw [hz]
    exact (B m).1.2.1.comp g.continuous
  have hzz (σ τ : Γ) : z (σ * τ) = z σ + T.ρ σ (z τ) := hext _ _ fun m ↦ by
    rw [hz, map_add, map_add, hact, hz, hz, map_mul, (B m).1.2.2]
    rfl
  let Z : contZ1 T := ⟨z, hzc, hzz⟩
  have huniq (c₁ c₂ : continuousCohomology 1 T) (h₁ : IsTateSystemClass g hT e red c₁ y)
      (h₂ : IsTateSystemClass g hT e red c₂ y) : c₁ = c₂ := by
    obtain ⟨z₁, rfl, h₁⟩ := h₁
    obtain ⟨z₂, rfl, h₂⟩ := h₂
    let S (m : ℕ) : Set (V m) :=
      {β | ∀ σ, (e m).symm (red m (z₁.1 σ - z₂.1 σ)) = g σ • β - β}
    have hS (m : ℕ) : (S m).Nonempty := by
      obtain ⟨w₁, hw₁, hwz₁⟩ := h₁ m
      obtain ⟨w₂, hw₂, hwz₂⟩ := h₂ m
      obtain ⟨β, hβ⟩ := coboundary_of_cocycleClass_eq_zero
        (continuous_res_ofDiscreteModule g (V m)) (w₁ - w₂) (by rw [map_sub, hw₁, hw₂, sub_self])
      refine ⟨β, fun σ ↦ ?_⟩
      have k₁ := (e m).eq_symm_apply.mpr (hwz₁ σ)
      have k₂ := (e m).eq_symm_apply.mpr (hwz₂ σ)
      rw [map_sub, map_sub, ← k₁, ← k₂]
      exact hβ σ
    let C (m : ℕ) : Set T := (fun t ↦ (e m).symm (red m t)) ⁻¹' S m
    have hCcl (m : ℕ) : IsClosed (C m) := (isClosed_discrete (S m)).preimage (hcont m)
    obtain ⟨t, ht⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
      (fun m t ht σ ↦ by
        have h : (e (m + 1)).symm (red (m + 1) (z₁.1 σ - z₂.1 σ)) =
            g σ • (e (m + 1)).symm (red (m + 1) t) - (e (m + 1)).symm (red (m + 1) t) := ht σ
        change (e m).symm (red m (z₁.1 σ - z₂.1 σ)) =
          g σ • (e m).symm (red m t) - (e m).symm (red m t)
        rw [← hred m (z₁.1 σ - z₂.1 σ), ← hred m t, h, map_sub, hφ])
      (fun m ↦ by
        obtain ⟨β, hβ⟩ := hS m
        obtain ⟨t, ht⟩ := hsurj m (e m β)
        exact ⟨t, by
          change (e m).symm (red m t) ∈ S m
          rwa [ht, AddEquiv.symm_apply_apply]⟩)
      (hCcl 0).isCompact hCcl
    rw [Set.mem_iInter] at ht
    have hd : z₁ - z₂ = ⟨_, coboundary_mem_contZ1 hT t⟩ := Subtype.ext (funext fun σ ↦
      hext _ _ fun m ↦ by
        change (e m).symm (red m (z₁.1 σ - z₂.1 σ)) = (e m).symm (red m (T.ρ σ t - t))
        rw [ht m σ, map_sub, map_sub, hact])
    rw [← sub_eq_zero, ← map_sub, hd, cocycleClass_coboundary]
  refine ⟨cocycleClass hT Z, ⟨Z, rfl, fun m ↦
    ⟨⟨_, comp_mem_contZ1 g (𝟙 _) (B m).1⟩, ?_, fun σ ↦ ?_⟩⟩, fun c hc ↦ huniq _ _ hc ?_⟩
  · exact (map_cocycleClass g (𝟙 _) (ha m) (continuous_res_ofDiscreteModule g (V m))
      (B m).1).symm.trans (congrArg _ (B m).2)
  · change e m ((B m).1.1 (g σ)) = red m (z σ)
    rw [← hz σ m, AddEquiv.apply_symm_apply]
  · exact ⟨Z, rfl, fun m ↦ ⟨⟨_, comp_mem_contZ1 g (𝟙 _) (B m).1⟩,
      (map_cocycleClass g (𝟙 _) (ha m) (continuous_res_ofDiscreteModule g (V m))
        (B m).1).symm.trans (congrArg _ (B m).2), fun σ ↦ by
      change e m ((B m).1.1 (g σ)) = red m (z σ)
      rw [← hz σ m, AddEquiv.apply_symm_apply]⟩⟩

end General

section Torsion

/-- Multiplication by `p` maps `A[p^{n+1}]` onto `A[p^n]` if it is onto on `A`. -/
theorem tateModuleTransition_surjective_of_nsmul {A : Type*} [AddCommGroup A] {p : ℕ}
    (h : Function.Surjective fun x : A ↦ p • x) (n : ℕ) :
    Function.Surjective (tateModuleTransition p A n) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  rw [AddSubgroup.torsionBy.nsmul_iff, pow_succ', mul_nsmul]
  rw [show p • y = (x : A) from hy]
  exact AddSubgroup.torsionBy.nsmul_iff.mp x.2

/-- The `p^n`-torsion of an abelian variety in characteristic zero is finite. -/
theorem finite_tateModuleLevel {k : Type} [Field k] [CharZero k] (A : SAV.AbVar k)
    (F : Type) [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Finite (TateModuleLevel p (A.Point F) n) :=
  have : Finite {x : A.Point F // (p ^ n) • x = 0} :=
    (SAV.PowAPI.finite A F (pow_pos (Fact.out : p.Prime).pos n)).to_subtype
  Finite.of_injective
    (fun x : TateModuleLevel p (A.Point F) n ↦
      (⟨x.val, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩ : {x : A.Point F // (p ^ n) • x = 0}))
    (fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h))

end Torsion

section Global

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] {𝒞 : CoverTower f p}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} {s : AbelianSplitting ρ} {χ : G →* ℤ_[p]ˣ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))] {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {r : Pi1 K F →* OuterPullback ρ} {ι : Kbar K F ≃ₐ[K] AlgebraicClosure K}

/-- **`c ∈ H¹(Gal(K̄/K), T_pJ_n)` is the class of the system `y`** of edge classes at the level
`T/p^n` (draft §5, splitglobal.tex l.156–172): for every `m`, the inflation of `y_m` along
`g : Gal(K̄/K) → Π/Δ` is the reduction of `c` modulo `p^m`, under the comparison
`e n m : V_{n,m} ≃ J_n[p^m]` and `ι : K̄ ≃ AlgebraicClosure K`. The draft's `c_n` is the class of
`metroClassSystem` (#811), for `g = G_K → G ≅ Π/Δ`. -/
def LevelComparison.IsTateClass (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq r ι)
    (g : GK K F →ₜ* OuterPullback ρ ⧸ geomKernel ρ) (n : ℕ)
    (c : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p))
    (y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)) : Prop :=
  IsTateSystemClass g (continuous_globalTateRep _ _ p) (𝓛.e n)
    (fun m ↦ (TateModule.levelMap ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom) m).comp
      (TateModule.proj m))
    c y

/-- **Every system of edge classes has exactly one class in `H¹(K, T_pJ_n)`** (draft §5,
splitglobal.tex l.166). Let `r` be the descended outer action `toDescended` and `π : G_K → G`
continuous, and `g = G_K → G ≅ Π/Δ`. Then for every compatible system `y` of edge classes at the
level `T/p^n` there is exactly one `c ∈ H¹(Gal(K̄/K), T_pJ_n)` whose reductions are the
inflations of the `y_m`.

Proof sketch. By `galois` (with `pi1Res` onto, since `f` is a section) the comparison
`e n m : V_{n,m} ≃ J_n[p^m](K̄)` is `G_K`-equivariant for the action through `g`, so the inflations
form a compatible system in `lim_m H¹(G_K, J_n[p^m])` (by `cast`, the transitions are the maps
`J_n[p^{m'}] → J_n[p^m]` of the Tate module). The groups `J_n[p^m](K̄)` are finite, so
`H¹(G_K, T_pJ_n) → lim_m H¹(G_K, J_n[p^m])` is bijective (J. Neukirch, A. Schmidt, K. Wingberg,
*Cohomology of number fields*, 2nd ed., Springer, 2008, Cor. 2.7.6). -/
theorem LevelComparison.existsUnique_isTateClass (hres : ∀ g, pi1Res K F (f g) = g)
    (π : GK K F →* G) (hπc : Continuous π) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    [CompactSpace (OuterPullback ρ)] [T2Space G]
    (𝓛 : LevelComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι) (n : ℕ)
    (y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)) :
    ∃! c : continuousCohomology 1 (globalTateRep (ofTC (𝒞.𝒥 n).J) (Kbar K F) p),
      𝓛.IsTateClass ((toQuotientGeomKernel ρ).comp ⟨π, hπc⟩) n c y := by
  set A := ofTC (𝒞.𝒥 n).J
  have hιι (P : A.Point (AlgebraicClosure K)) :
      A.map ι.toAlgHom (A.map ι.symm.toAlgHom P) = P := by
    rw [← A.map_comp, show ι.toAlgHom.comp ι.symm.toAlgHom = AlgHom.id K _ from
      AlgHom.ext fun x ↦ ι.apply_symm_apply x, A.map_id]
  have hιι' (P : A.Point (Kbar K F)) : A.map ι.symm.toAlgHom (A.map ι.toAlgHom P) = P := by
    rw [← A.map_comp, show ι.symm.toAlgHom.comp ι.toAlgHom = AlgHom.id K _ from
      AlgHom.ext fun x ↦ ι.symm_apply_apply x, A.map_id]
  let ιL (m : ℕ) := TateModule.levelMap (p := p) (A.map ι.toAlgHom) m
  let ιL' (m : ℕ) := TateModule.levelMap (p := p) (A.map ι.symm.toAlgHom) m
  have hL (m : ℕ) (x) : ιL m (ιL' m x) = x := Subtype.ext (hιι _)
  have hL' (m : ℕ) (x) : ιL' m (ιL m x) = x := Subtype.ext (hιι' _)
  have := finite_tateModuleLevel A (Kbar K F) p
  have : CompactSpace (globalTateRep A (Kbar K F) p) :=
    inferInstanceAs (CompactSpace (TateModule p (A.Point (Kbar K F))))
  have : IsAlgClosed (Kbar K F) := IsAlgClosure.isAlgClosed K
  have hsurjT := tateModuleTransition_surjective_of_nsmul
    (SAV.PowAPI.surj A (Kbar K F) (Fact.out : p.Prime).pos)
  let e := 𝓛.e n
  let red (m : ℕ) :
      globalTateRep A (Kbar K F) p →+ TateModuleLevel p (A.Point (AlgebraicClosure K)) m :=
    (ιL m).comp (TateModule.proj m)
  let g : GK K F →ₜ* OuterPullback ρ ⧸ geomKernel ρ := (toQuotientGeomKernel ρ).comp ⟨π, hπc⟩
  let φ (m : ℕ) := (levelEdgeCoeffsCast p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) (Nat.le_succ m)).u
  have hφ (m : ℕ) :=
    (levelEdgeCoeffsCast p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n) (Nat.le_succ m)).u_smul
  have hred (m : ℕ) (t : globalTateRep A (Kbar K F) p) :
      φ m ((e (m + 1)).symm (red (m + 1) t)) = (e m).symm (red m t) := by
    apply (e m).injective
    apply Subtype.ext
    rw [AddEquiv.apply_symm_apply, 𝓛.cast n (Nat.le_succ m), AddEquiv.apply_symm_apply]
    change p ^ (m + 1 - m) • A.map ι.toAlgHom (TateModule.proj (m + 1) t : A.Point (Kbar K F)) =
      A.map ι.toAlgHom (TateModule.proj m t : A.Point (Kbar K F))
    rw [← map_nsmul, ← TateModule.coe_proj_eq_pow_sub_nsmul t (Nat.le_succ m)]
  have hg (σ : GK K F) :
      g σ = QuotientGroup.mk (toDescended ρ (π.comp (pi1Res K F)) hπ (f σ)) := by
    change (quotientGeomKernelEquiv ρ).symm (π σ) = _
    rw [MulEquiv.symm_apply_eq, quotientGeomKernelEquiv_mk, proj_toDescended,
      MonoidHom.comp_apply, hres]
  have hact (m : ℕ) (σ : GK K F) (t : globalTateRep A (Kbar K F) p) :
      (e m).symm (red m ((globalTateRep A (Kbar K F) p).ρ σ t)) =
        g σ • (e m).symm (red m t) := by
    apply (e m).injective
    rw [hg, 𝓛.galois, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hres]
    apply Subtype.ext
    change A.map ι.toAlgHom (A.map σ.toAlgHom (TateModule.proj m t : A.Point (Kbar K F))) =
      A.map (ι.autCongr σ).toAlgHom (A.map ι.toAlgHom (TateModule.proj m t : A.Point (Kbar K F)))
    have hc : (ι.autCongr σ).toAlgHom.comp ι.toAlgHom = ι.toAlgHom.comp σ.toAlgHom :=
      AlgHom.ext fun x ↦ by simp [AlgEquiv.autCongr_apply]
    rw [← A.map_comp, ← A.map_comp]
    exact (congrArg (fun φ ↦ A.map φ (TateModule.proj m t : A.Point (Kbar K F))) hc).symm
  have hsurj (m : ℕ) : Function.Surjective (red m) := fun x ↦ by
    obtain ⟨t, ht⟩ := TateModule.proj_surjective hsurjT m (ιL' m x)
    exact ⟨t, by change ιL m (TateModule.proj m t) = x; rw [ht, hL]⟩
  have hcont (m : ℕ) : Continuous fun t ↦ (e m).symm (red m t) :=
    ((TateModule.isLocallyConstant_proj m).comp fun x ↦ (e m).symm (ιL m x)).continuous
  have hlim (v : ∀ m, (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
      (hv : ∀ m, φ m (v (m + 1)) = v m) :
      ∃ t : globalTateRep A (Kbar K F) p, ∀ m, (e m).symm (red m t) = v m := by
    refine ⟨TateModule.mk (fun m ↦ ιL' m (e m (v m))) fun m ↦ Subtype.ext ?_, fun m ↦ ?_⟩
    · rw [tateModuleTransition_apply, ← hv m]
      change p • A.map ι.symm.toAlgHom (e (m + 1) (v (m + 1)) : A.Point (AlgebraicClosure K)) =
        A.map ι.symm.toAlgHom (e m (φ m (v (m + 1))) : A.Point (AlgebraicClosure K))
      rw [𝓛.cast n (Nat.le_succ m), show m + 1 - m = 1 by omega, pow_one, map_nsmul]
    · change (e m).symm (ιL m (ιL' m (e m (v m)))) = v m
      rw [hL, AddEquiv.symm_apply_apply]
  have hinj (t : globalTateRep A (Kbar K F) p) (ht : ∀ m, red m t = 0) : t = 0 :=
    TateModule.ext fun m ↦ by
      have h := congrArg (ιL' m) (ht m)
      change ιL' m (ιL m (TateModule.proj m t)) = _ at h
      rw [hL', map_zero] at h
      exact h.trans (map_zero _).symm
  have hcontT (f' : GK K F → globalTateRep A (Kbar K F) p)
      (hf : ∀ m, Continuous fun σ ↦ (e m).symm (red m (f' σ))) : Continuous f' := by
    refine TateModule.continuous_iff.2 fun m ↦ ?_
    convert ((IsLocallyConstant.iff_continuous _).mpr (hf m)).comp
      (fun v ↦ ιL' m (e m v)) using 1
    funext σ
    change TateModule.proj m (f' σ) = ιL' m (e m ((e m).symm (ιL m (TateModule.proj m (f' σ)))))
    rw [AddEquiv.apply_symm_apply, hL']
  have hy (m : ℕ) : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (φ m).toIntLinearMap (hφ m)) 1 (y.1 (m + 1)) = y.1 m :=
    y.2 (Nat.le_succ m)
  exact IsTateSystemClass.existsUnique g (continuous_globalTateRep _ _ p) e red φ hφ hred hact
    hsurj hcont hlim hinj hcontT y hy

end Global

section LocalLim

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  [CompactSpace (OuterPullback ρ)] [T2Space (Field.absoluteGaloisGroup k)]
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ}
  {H : Subgroup (Gamma ρ)} [Finite (Gamma ρ ⧸ H)]
  {hρ : Continuous ρ} {hχ : Continuous χ} {hH : IsOpen (H : Set (Gamma ρ))}
  {A : SAV.AbVar k}

/-- **Every local system of edge classes has exactly one class in `H¹(k, T_pA)`**, for a
comparison `e_m : V_m ≃ A[p^m](k̄)` that is equivariant for `Π_v` and turns the reductions
`ℤ/p^{m'} → ℤ/p^m` into multiplication by `p^{m'-m}`, as `LocalLevelComparison.galoisC`, `castC`
(and `galoisZ`, `castZ`) say. -/
theorem existsUnique_isTateSystemClass_tateRep
    (e : ∀ m, (levelEdgeCoeffs p s χ H m hρ hχ hH).V ≃+
      TateModuleLevel p (A.Point (k̄ k)) m)
    (hg : ∀ (m : ℕ) (x : OuterPullback ρ) (v : (levelEdgeCoeffs p s χ H m hρ hχ hH).V),
      e m ((QuotientGroup.mk x : OuterPullback ρ ⧸ geomKernel ρ) • v) =
        TateModule.levelMap (A.map (OuterPullback.proj ρ x).toAlgHom) m (e m v))
    (hcast : ∀ {m m' : ℕ} (h : m ≤ m') (v : (levelEdgeCoeffs p s χ H m' hρ hχ hH).V),
      (e m ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u v) : A.Point (k̄ k)) =
        p ^ (m' - m) • (e m' v : A.Point (k̄ k)))
    (y : levelEdgeSystem p s χ H hρ hχ hH) :
    ∃! c : continuousCohomology 1 (tateRep A k p),
      IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
        (fun m ↦ TateModule.proj m) c y := by
  have := finite_tateModuleLevel A (k̄ k) p
  have : CompactSpace (tateRep A k p) := inferInstanceAs (CompactSpace (TateMod A k p))
  have hsurjT := tateModuleTransition_surjective_of_nsmul
    (SAV.PowAPI.surj A (k̄ k) (Fact.out : p.Prime).pos)
  let φ (m : ℕ) := (levelEdgeCoeffsCast p s χ H hρ hχ hH (Nat.le_succ m)).u
  have hφ (m : ℕ) := (levelEdgeCoeffsCast p s χ H hρ hχ hH (Nat.le_succ m)).u_smul
  have hred (m : ℕ) (t : tateRep A k p) :
      φ m ((e (m + 1)).symm (TateModule.proj (m + 1) t)) = (e m).symm (TateModule.proj m t) := by
    apply (e m).injective
    apply Subtype.ext
    rw [AddEquiv.apply_symm_apply, hcast, AddEquiv.apply_symm_apply]
    exact (TateModule.coe_proj_eq_pow_sub_nsmul t (Nat.le_succ m)).symm
  have hact (m : ℕ) (σ : Field.absoluteGaloisGroup k) (t : tateRep A k p) :
      (e m).symm (TateModule.proj m ((tateRep A k p).ρ σ t)) =
        toQuotientGeomKernel ρ σ • (e m).symm (TateModule.proj m t) := by
    obtain ⟨x, rfl⟩ := OuterPullback.proj_surjective ρ σ
    have hx : toQuotientGeomKernel ρ (OuterPullback.proj ρ x) = QuotientGroup.mk x :=
      (quotientGeomKernelEquiv ρ).symm_apply_apply (QuotientGroup.mk x)
    apply (e m).injective
    rw [hx, hg, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  have hlim (v : ∀ m, (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (hv : ∀ m, φ m (v (m + 1)) = v m) :
      ∃ t : tateRep A k p, ∀ m, (e m).symm (TateModule.proj m t) = v m := by
    refine ⟨TateModule.mk (fun m ↦ e m (v m)) fun m ↦ Subtype.ext ?_, fun m ↦ ?_⟩
    · rw [tateModuleTransition_apply, ← hv m, hcast, show m.succ - m = 1 by omega, pow_one]
    · exact (e m).symm_apply_apply (v m)
  have hinj (t : tateRep A k p) (ht : ∀ m, TateModule.proj m t = 0) : t = 0 :=
    TateModule.ext fun m ↦ (ht m).trans (map_zero _).symm
  have hcontT (f : Field.absoluteGaloisGroup k → tateRep A k p)
      (hf : ∀ m, Continuous fun σ ↦ (e m).symm (TateModule.proj m (f σ))) : Continuous f := by
    refine TateModule.continuous_iff.2 fun m ↦ ?_
    convert ((IsLocallyConstant.iff_continuous _).mpr (hf m)).comp (e m) using 1
    funext σ
    exact ((e m).apply_symm_apply _).symm
  have hy (m : ℕ) : TauCeti.ContinuousCohomology.coeffMap
      (ofDiscreteModuleMap (φ m).toIntLinearMap (hφ m)) 1 (y.1 (m + 1)) = y.1 m :=
    y.2 (Nat.le_succ m)
  exact IsTateSystemClass.existsUnique (toQuotientGeomKernel ρ) (continuous_tateRep A k p) e
    (fun m ↦ TateModule.proj m) φ hφ hred hact
    (fun m ↦ TateModule.proj_surjective hsurjT m)
    (fun m ↦ ((TateModule.isLocallyConstant_proj m).comp (e m).symm).continuous)
    hlim hinj hcontT y hy

end LocalLim

section Local

variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]
  {k : Type} [Field k] [CharZero k] {ρ : Field.absoluteGaloisGroup k →* ContinuousOut D}
  {p : ℕ} [Fact p.Prime] {s : AbelianSplitting ρ} {χ : Field.absoluteGaloisGroup k →* ℤ_[p]ˣ}
  {L W : Subgroup (TopologicalAbelianization D)} {hL : IsImageStable ρ L}
  {hW : IsImageStable ρ W} {b : ℕ}
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]
  [∀ n : ℕ, Finite (Gamma ρ ⧸ localLevel ρ p hL b n)]
  [∀ n : ℕ, Finite (Gamma ρ ⧸
    gammaSubgroup ρ (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
  {hρ : Continuous ρ} {hχ : Continuous χ}
  {hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))}
  {hH : ∀ n : ℕ, IsOpen (localLevel ρ p hL b n : Set (Gamma ρ))}
  {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k} {O : ValuationSubring k}
  {𝒢 : GoodModels 𝒥 z O} {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {W' : Submodule ℤ_[p] (tate 𝒥 Ω p)}
  {qZ : ∀ n : ℕ, ZQuotient 𝒥 z 𝒢 Ω hV p b n} {𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem}
  {Cn : ℕ → SmoothProjCurve k} {isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover 𝒥 z (p ^ n)}
  {𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem} [CompactSpace (OuterPullback ρ)]

/-- **`c ∈ H¹(k, T_pJ_{C_n})` is the class of the local system `y`** at the level `T/p^n` (draft
§5, splitglobal.tex l.174–183): the reductions of `c` are the inflations of the `y_m` along
`G_k ≅ Π_v/Δ`, under `eC n m`. -/
def LocalLevelComparison.IsTateClassC
    (𝓛 : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    (c : continuousCohomology 1 (tateRep (ofTC (𝒥C n).J) k p))
    (y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n)) : Prop :=
  haveI : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep _ k p) (𝓛.eC n)
    (fun m ↦ TateModule.proj m) c y

/-- **`c ∈ H¹(k, T_pJ'_n)` is the class of the local system `y`** at the level `T_{b,n}` (draft §5,
splitglobal.tex l.174–183): the reductions of `c` are the inflations of the `y_m` along
`G_k ≅ Π_v/Δ`, under `eZ n m`. This is the identification of the domain of `λ_n` in Lemma 5.4
(`splitfactor`) with `H¹(k, T_pJ'_n)`. -/
def LocalLevelComparison.IsTateClassZ
    (𝓛 : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ)
    (c : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p))
    (y : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n)) : Prop :=
  haveI : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  IsTateSystemClass (toQuotientGeomKernel ρ) (continuous_tateRep _ k p) (𝓛.eZ n)
    (fun m ↦ TateModule.proj m) c y

/-- **Every local system of edge classes has exactly one class in `H¹(k, T_pJ)`** (draft §5,
splitglobal.tex l.174–183), at the levels `T/p^n` (for `J_{C_n}`) and `T_{b,n}` (for `J'_n`).

Proof sketch. By `galoisC` and `galoisZ` the comparisons are `G_k`-equivariant for the action
through `G_k ≅ Π_v/Δ`, and by `castC`, `castZ` the systems of inflations are compatible for the
transitions of the Tate modules. The groups `J[p^m](k̄)` are finite, so
`H¹(k, T_pJ) → lim_m H¹(k, J[p^m])` is bijective (J. Neukirch, A. Schmidt, K. Wingberg,
*Cohomology of number fields*, 2nd ed., Springer, 2008, Cor. 2.7.6). -/
theorem LocalLevelComparison.existsUnique_isTateClass
    (𝓛 : LocalLevelComparison s χ hW hρ hχ hq hH W' qZ 𝒥Z isoC 𝒥C) (n : ℕ) :
    (∀ y : levelEdgeSystem p s χ (gammaLevel ρ (p ^ n)) hρ hχ (hq n),
      ∃! c : continuousCohomology 1 (tateRep (ofTC (𝒥C n).J) k p), 𝓛.IsTateClassC n c y) ∧
    ∀ y : levelEdgeSystem p s χ (localLevel ρ p hL b n) hρ hχ (hH n),
      ∃! c : continuousCohomology 1 (tateRep (ofTC (𝒥Z n).J) k p), 𝓛.IsTateClassZ n c y := by
  have : T2Space (Field.absoluteGaloisGroup k) := krullTopology_t2
  exact ⟨fun y ↦ existsUnique_isTateSystemClass_tateRep (𝓛.eC n) (𝓛.galoisC n) (𝓛.castC n) y,
    fun y ↦ existsUnique_isTateSystemClass_tateRep (𝓛.eZ n) (𝓛.galoisZ n) (𝓛.castZ n) y⟩

end Local

end SectionConjecture

end
