import SectionConjecture.Phase2.AllHigh.LinearAlgebra

/-!
# The rank count for the copies of the high columns

Linear algebra for `highProjectionExcluded_copies`, §5 of *The Abelian Zilber–Pink Conjecture*
(24 September 2026), proof of `lemma:fixed-low-point` (`05-minimal.tex`, lines 258–310). A linear
map `Φ` acts on `t + 1` columns, the column `0` being low, and `Φ'` acts on `c` copies of the high
columns. The kernel of `Φ'` consists of the tuples whose copies all extend, with one common low
vector `v₀`, to vectors in the kernel of `Φ`. If `c` exceeds the dimension of the columns, then on
a product `⊕ H` of subspaces of the copies, the ranks of `Φ` on the copies `0 ⊕ H_j` sum to less
than the rank of `Φ'` plus the number of copies with `H_j ≠ 0`.
-/

open Module

namespace SectionConjecture.Phase2

/-- **The rank count for the copies.** Let the kernel of `Φ'` on `c` copies of `t` columns be the
tuples whose copies all extend, with one common low vector, to vectors in the kernel of `Φ` on
`t + 1` columns, and let `c` exceed the dimension of `L`. Then for subspaces `H` of the columns of
the copies, the ranks of `Φ` on the copies `0 ⊕ H_j` sum to less than the rank of `Φ'` on `⊕ H`
plus any positive bound `r` for the number of copies with `H_j ≠ 0`. -/
theorem sum_finrank_map_lt {𝕜 L W W' : Type*} [Field 𝕜] [AddCommGroup L] [Module 𝕜 L]
    [FiniteDimensional 𝕜 L] [AddCommGroup W] [Module 𝕜 W] [AddCommGroup W'] [Module 𝕜 W']
    {t c : ℕ} (Φ : (Fin (t + 1) → L) →ₗ[𝕜] W) (Φ' : (Fin (c * t) → L) →ₗ[𝕜] W')
    (hker : ∀ v, Φ' v = 0 ↔ ∃ v₀ : L, ∀ j : Fin c,
      Φ (Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → L) = 0)
    (H : Fin (c * t) → Submodule 𝕜 L) (hc : finrank 𝕜 L < c) {r : ℕ} (hr : 0 < r)
    (hrH : (Finset.univ.filter fun j : Fin c => ∃ ℓ, H (finProdFinEquiv (j, ℓ)) ≠ ⊥).card ≤ r) :
    ∑ j : Fin c, finrank 𝕜 ((Submodule.pi Set.univ
        (Fin.cons ⊥ fun ℓ => H (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → Submodule 𝕜 L)).map Φ) <
      finrank 𝕜 ((Submodule.pi Set.univ H).map Φ') + r := by
  classical
  set e : Fin c × Fin t ≃ Fin (c * t) := finProdFinEquiv with he
  set K : Submodule 𝕜 (Fin (c * t) → L) := Submodule.pi Set.univ H with hK
  set Kj : Fin c → Submodule 𝕜 (Fin (t + 1) → L) := fun j => Submodule.pi Set.univ
    (Fin.cons ⊥ fun ℓ => H (e (j, ℓ)) : Fin (t + 1) → Submodule 𝕜 L) with hKj
  have hmemKj (j : Fin c) (u : Fin (t + 1) → L) :
      u ∈ Kj j ↔ u 0 = 0 ∧ ∀ ℓ, u ℓ.succ ∈ H (e (j, ℓ)) := by
    simp only [hKj, Submodule.mem_pi, Set.mem_univ, true_implies, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, Submodule.mem_bot]
  -- The high part of the copy `j`, with low coordinate zero.
  let Γ (j : Fin c) : (Fin (c * t) → L) →ₗ[𝕜] (Fin (t + 1) → L) :=
    LinearMap.pi (Fin.cons 0 fun ℓ => LinearMap.proj (e (j, ℓ)))
  have hΓ (j : Fin c) (v : Fin (c * t) → L) :
      Γ j v = Fin.cons 0 fun ℓ => v (e (j, ℓ)) := by
    funext i
    refine Fin.cases ?_ (fun ℓ => ?_) i
    · simp [Γ]
    · simp [Γ]
  have hcons (v₀ : L) (j : Fin c) (v : Fin (c * t) → L) :
      (Fin.cons v₀ fun ℓ => v (e (j, ℓ)) : Fin (t + 1) → L) = Pi.single 0 v₀ + Γ j v := by
    rw [hΓ]
    funext i
    refine Fin.cases ?_ (fun ℓ => ?_) i
    · simp
    · simp
  have hΓK (j : Fin c) {v : Fin (c * t) → L} (hv : v ∈ K) : Γ j v ∈ Kj j := by
    rw [hmemKj, hΓ]
    exact ⟨rfl, fun ℓ => by simpa using hv (e (j, ℓ)) (Set.mem_univ _)⟩
  let Θ : (Fin (c * t) → L) →ₗ[𝕜] (Fin c → W) := LinearMap.pi fun j => Φ ∘ₗ Γ j
  -- The ranks in the copies are at most the rank of `Θ` on `K`.
  have hsum : ∑ j, finrank 𝕜 ((Kj j).map Φ) ≤ finrank 𝕜 (K.map Θ) := by
    rw [← Module.finrank_pi_fintype]
    let π : K.map Θ →ₗ[𝕜] ((j : Fin c) → (Kj j).map Φ) := LinearMap.pi fun j =>
      ((LinearMap.proj j).domRestrict (K.map Θ)).codRestrict ((Kj j).map Φ) fun w => by
        obtain ⟨v, hv, hvw⟩ := Submodule.mem_map.mp w.2
        refine Submodule.mem_map.mpr ⟨Γ j v, hΓK j hv, ?_⟩
        simp [← hvw, Θ]
    refine LinearMap.finrank_le_finrank_of_surjective (f := π) fun u => ?_
    choose a ha hΦa using fun j => Submodule.mem_map.mp (u j).2
    let v : Fin (c * t) → L := fun q => a (e.symm q).1 (e.symm q).2.succ
    have hv : v ∈ K := fun q _ => by
      have := ((hmemKj _ _).mp (ha (e.symm q).1)).2 (e.symm q).2
      simpa [v] using this
    have hΓv (j : Fin c) : Γ j v = a j := by
      rw [hΓ]
      funext i
      refine Fin.cases ?_ (fun ℓ => ?_) i
      · exact ((hmemKj j _).mp (ha j)).1.symm
      · simp [v]
    refine ⟨⟨Θ v, Submodule.mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
    funext j
    apply Subtype.ext
    simp [π, Θ, hΓv, hΦa]
  have hsum' : ∑ j : Fin c, finrank 𝕜 ((Submodule.pi Set.univ
      (Fin.cons ⊥ fun ℓ => H (e (j, ℓ)) : Fin (t + 1) → Submodule 𝕜 L)).map Φ) ≤
        finrank 𝕜 (K.map Θ) := hsum
  have hrnΘ := Θ.finrank_map_add_finrank_inf_ker K
  have hrnΦ' := Φ'.finrank_map_add_finrank_inf_ker K
  by_cases hA : ∃ j₀, ∀ ℓ, H (e (j₀, ℓ)) = ⊥
  · -- A zero copy: the kernel of `Φ'` on `K` lies in that of `Θ`.
    obtain ⟨j₀, hj₀⟩ := hA
    have hle : K ⊓ LinearMap.ker Φ' ≤ K ⊓ LinearMap.ker Θ := by
      rintro v ⟨hvK, hv⟩
      refine ⟨hvK, ?_⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hv ⊢
      obtain ⟨v₀, hv₀⟩ := (hker v).mp hv
      have h0 : Γ j₀ v = 0 := by
        rw [hΓ]
        funext i
        refine Fin.cases ?_ (fun ℓ => ?_) i
        · rfl
        · have hmem : v (e (j₀, ℓ)) ∈ H (e (j₀, ℓ)) := hvK _ (Set.mem_univ _)
          rw [hj₀ ℓ, Submodule.mem_bot] at hmem
          simp [hmem]
      have hlow : Φ (Pi.single 0 v₀) = 0 := by
        simpa [hcons, h0] using hv₀ j₀
      funext j
      have := hv₀ j
      rw [hcons, map_add, hlow, zero_add] at this
      simpa [Θ] using this
    have := Submodule.finrank_mono hle
    omega
  · -- Every copy is nonzero: `Θ` sends the kernel of `Φ'` into the image of the low vectors.
    push Not at hA
    have hrc : c ≤ r := by
      rw [Finset.filter_true_of_mem fun j _ => hA j, Finset.card_univ, Fintype.card_fin] at hrH
      exact hrH
    set N' := K ⊓ LinearMap.ker Φ'
    set M' := K ⊓ LinearMap.ker Θ
    let μ : L →ₗ[𝕜] (Fin c → W) :=
      LinearMap.pi fun _ => Φ ∘ₗ LinearMap.single 𝕜 (fun _ : Fin (t + 1) => L) 0
    have hrn := Θ.finrank_map_add_finrank_inf_ker N'
    have h1 : finrank 𝕜 (N'.map Θ) ≤ finrank 𝕜 L := by
      refine le_trans (Submodule.finrank_mono ?_) (LinearMap.finrank_range_le μ)
      rintro _ ⟨v, hv, rfl⟩
      have hv' : Φ' v = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2
      obtain ⟨v₀, hv₀⟩ := (hker v).mp hv'
      refine ⟨-v₀, ?_⟩
      funext j
      have := hv₀ j
      rw [hcons, map_add, add_eq_zero_iff_eq_neg] at this
      simp only [μ, Θ, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply]
      rw [LinearMap.single_apply, Pi.single_neg, map_neg, this, neg_neg]
    have h2 : finrank 𝕜 ↥(N' ⊓ LinearMap.ker Θ) ≤ finrank 𝕜 M' :=
      Submodule.finrank_mono fun v hv => ⟨hv.1.1, hv.2⟩
    omega

/-- **The rank count for the copies**, in the form of the projection exclusion. The matrices
`∑ a, w a • D a` and `∑ a, w' a • D' a` of linear maps are composed with `E₀ j` (zero in the low
column, `E` on the copy `j`) and with `E`, and `S` contains the copies on which `E` is nonzero. -/
theorem sum_finrank_span_lt {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    {t c m m' : ℕ} (w : Fin m → ℂ) (D : Fin m → Fin (t + 1) → Fin (t + 1) → L →ₗ[ℂ] L)
    (w' : Fin m' → ℂ) (D' : Fin m' → Fin (c * t) → Fin (c * t) → L →ₗ[ℂ] L)
    (hker : ∀ v : Fin (c * t) → L,
      (∀ q, ∑ a, ∑ q', w' a • D' a q q' (v q') = 0) ↔
        ∃ v₀ : L, ∀ (j : Fin c) (l : Fin (t + 1)),
          ∑ a, ∑ l', w a • D a l l'
            ((Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → L) l') = 0)
    (E : Fin (c * t) → L →ₗ[ℂ] L) (E₀ : Fin c → Fin (t + 1) → L →ₗ[ℂ] L)
    (hE₀ : ∀ j, E₀ j 0 = 0) (hE₀' : ∀ j ℓ, E₀ j ℓ.succ = E (finProdFinEquiv (j, ℓ)))
    (hc : finrank ℂ L < c) (S : Finset (Fin c)) (hS : S.Nonempty)
    (hES : ∀ j ℓ, E (finProdFinEquiv (j, ℓ)) ≠ 0 → j ∈ S) :
    ∑ j, finrank ℂ (Submodule.span ℂ (Set.range fun x : Fin (t + 1) → L =>
        fun l => ∑ a, ∑ l', w a • D a l l' (E₀ j l' (x l')))) <
      finrank ℂ (Submodule.span ℂ (Set.range fun x : Fin (c * t) → L =>
        fun q => ∑ a, ∑ q', w' a • D' a q q' (E q' (x q')))) + S.card := by
  classical
  have hker' (v : Fin (c * t) → L) : AllHigh.matrixMap D' w' v = 0 ↔ ∃ v₀ : L, ∀ j : Fin c,
      AllHigh.matrixMap D w
        (Fin.cons v₀ fun ℓ => v (finProdFinEquiv (j, ℓ)) : Fin (t + 1) → L) = 0 := by
    simp only [funext_iff, Pi.zero_apply, AllHigh.matrixMap_apply]
    exact hker v
  have hspan (j : Fin c) : Submodule.span ℂ (Set.range fun x : Fin (t + 1) → L =>
      fun l => ∑ a, ∑ l', w a • D a l l' (E₀ j l' (x l'))) =
        (Submodule.pi Set.univ (Fin.cons ⊥ fun ℓ => LinearMap.range (E (finProdFinEquiv (j, ℓ))) :
          Fin (t + 1) → Submodule ℂ L)).map (AllHigh.matrixMap D w) := by
    rw [← AllHigh.map_pi_range D w (E₀ j) _ fun x l => rfl]
    congr 2
    funext l
    refine Fin.cases ?_ (fun ℓ => ?_) l
    · rw [Fin.cons_zero, hE₀, LinearMap.range_zero]
    · rw [Fin.cons_succ, hE₀']
  have hspan' : Submodule.span ℂ (Set.range fun x : Fin (c * t) → L =>
      fun q => ∑ a, ∑ q', w' a • D' a q q' (E q' (x q'))) =
        (Submodule.pi Set.univ fun q => LinearMap.range (E q)).map (AllHigh.matrixMap D' w') :=
    (AllHigh.map_pi_range D' w' E _ fun x q => rfl).symm
  rw [Finset.sum_congr rfl fun j _ =>
    congrArg (fun P : Submodule ℂ (Fin (t + 1) → L) => finrank ℂ P) (hspan j), hspan']
  refine sum_finrank_map_lt (AllHigh.matrixMap D w) (AllHigh.matrixMap D' w') hker'
    (fun q => LinearMap.range (E q)) hc hS.card_pos (Finset.card_le_card ?_)
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨ℓ, hℓ⟩
  exact hES j ℓ fun h0 => hℓ (by rw [h0, LinearMap.range_zero])

end SectionConjecture.Phase2
