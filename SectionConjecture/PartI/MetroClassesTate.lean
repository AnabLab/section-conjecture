import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Standard.KummerLocalization
import SectionConjecture.Standard.LocalKummer
import SectionConjecture.Standard.ContinuousCocycles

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
* `LevelComparison.existsUnique_isTateClass`, `LocalLevelComparison.existsUnique_isTateClass`
  (`sorry`): every compatible system has exactly one class.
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

end General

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
  sorry

end Global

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
  sorry

end Local

end SectionConjecture

end
