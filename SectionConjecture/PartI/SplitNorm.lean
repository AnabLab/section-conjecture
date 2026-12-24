import SectionConjecture.PartI.SplitNormSteps

/-!
# The local norm at the growing level (#717, Theorem 4.3 `thm:splitnorm`)

Draft §4, `splitlocal.tex` l.321–358: "For `b, s ≥ 1` fixed, there are `ℚ_p`-subspaces
`V_n ⊂ Lie B_n(k)` of dimension at most `C_{b,s}(1+n)p^{(f−1)n}` such that for all sufficiently
large `n` and all `P ∈ J_{C_n}(k)^∧_p`,
`log_{B_n} a_n π_{n,*} P ∈ (V_n ∩ log_{B_n} B_n(k)) + p^{s−1} log_{B_n} B_n(k)`."

The setting is that of §2 and §4 (l.3–9): `k/ℚ_p` is finite and unramified, `k ⊆ ℂ_p`, the curve
`X/k` has genus `g ≥ 2` and good reduction with good models `𝒢`, `p > 2g`, `M = 1`, and the
`p`-rank `f` of the special fibre of `J` is positive. The geometric point is `Ω = ℂ_p` with
`V = O_{ℂ_p}`. The objects are those of `PartI/SplitLocal.lean`: `T = T_p J(ℂ_p) ⊇ L`,
`Z_n = C_n / (p^b L + p^n T)` with `π_n : C_n → Z_n`, `J'_n = J_{Z_n}`, and
`a_n : J'_n → B_n` for the projector `E` of `W`.

**The form of the statement.**
* **`log` is replaced by the group.** `B_n(k)` is a compact `p`-adic Lie group: `log_{B_n}` is a
  homomorphism `B_n(k) → Lie B_n(k)` whose kernel is the torsion and whose image `Λ_n` is a
  `ℤ_p`-lattice. The draft's conclusion is therefore equivalent to: there is a finite set
  `S ⊆ B_n(k)` with `|S| ≤ C_{b,s}(1+n)p^{(f−1)n}` such that `a_n π_{n,*} P` lies in
  `⟨S⟩ + p^{s−1} B_n(k)` up to torsion. Given `V_n`, take for `S` preimages of a `ℤ_p`-basis
  of `V_n ∩ Λ_n` (its rank is at most `dim V_n`, and `ℤ` is dense in `ℤ_p`). Conversely, let
  `V_n` be the span of `log S`. This is the form in which the proof of Theorem 5.1 uses the
  theorem (`splitglobal.tex` l.559–575, #719): a homomorphism from `B_n(k)` to a torsion-free
  `ℤ_p`-module, such as `λ_n κ_{J'_n} i_n`, kills the torsion, so it sends `a_n π_{n,*} P` into
  the span of the images of `S` plus `p^{s−1}` times the target.
* **`J_{C_n}(k)` instead of its completion.** `J_{C_n}(k)` is compact with an open subgroup
  isomorphic to `ℤ_p^d`, so `J_{C_n}(k) → J_{C_n}(k)^∧_p` is onto, and both sides of the
  statement only depend on the image.
* **`C_n` and the Jacobians are parameters.** `C_n` is any curve `C` with an isomorphism to the
  local cover `X ×_{J,[p^n]} J` (`LocalCover.exists_smoothProjCurve`). `J_{C_n}` and `J'_n` are
  given by any coherent Abel–Jacobi systems. `π_{n,*}` is `AbelJacobiSystem.pushforward`.
* **`W` is asserted to exist.** The draft's `W ⊆ L/pL` (l.37–50) is the annihilator of the
  kernel of the map from rows modulo `p` to the special Kummer classes of §3. It has dimension
  `f` and is Galois stable. In the convention of `SplitLocal` it is `W/pL` for a submodule
  `W ⊆ L`, which is all that the later steps use: `|W/(W ∩ pL)| = p^f` gives
  `|wImage| = p^f` (`card_wImage`), Galois stability gives the descent of `E`
  (`exists_smallE_descent`), and a basis of `L` with first vector in `W ∖ pL` is the choice in
  Proposition 4.4. The statement asserts that some `W` with these properties satisfies the
  theorem. The proof takes the draft's `W`, which §3 defines (#716).
-/

noncomputable section

namespace SectionConjecture.SplitLocal

open AlgebraicGeometry CategoryTheory LocalCover CpExt
open scoped Pointwise

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] [Algebra k ℂ_[p]] [IsScalarTower ℚ_[p] k ℂ_[p]]
  {X : SmoothProjCurve k} (𝒥 : X.AbelJacobiSystem) (z : X.Point k)

/-- The points of `B(ℂ_p)` that lie in `⟨S⟩ + c B(k)` up to torsion, with `B(k) ⊆ B(ℂ_p)`. -/
private def nearSubgroup (B : SAV.AbVar k) (S : Set (B.Point k)) (c : ℕ) :
    AddSubgroup (B.Point ℂ_[p]) where
  carrier := {x | ∃ t ∈ AddSubgroup.closure S, ∃ R : B.Point k, ∃ j : ℕ, 0 < j ∧
    j • (x - B.map (Algebra.ofId k ℂ_[p]) t - B.map (Algebra.ofId k ℂ_[p]) (c • R)) = 0}
  add_mem' := by
    rintro x y ⟨t, ht, R₁, i, hi, hx⟩ ⟨u, hu, R₂, j, hj, hy⟩
    refine ⟨t + u, add_mem ht hu, R₁ + R₂, i * j, Nat.mul_pos hi hj, ?_⟩
    have e : x + y - B.map (Algebra.ofId k ℂ_[p]) (t + u) -
        B.map (Algebra.ofId k ℂ_[p]) (c • (R₁ + R₂)) =
        (x - B.map (Algebra.ofId k ℂ_[p]) t - B.map (Algebra.ofId k ℂ_[p]) (c • R₁)) +
          (y - B.map (Algebra.ofId k ℂ_[p]) u - B.map (Algebra.ofId k ℂ_[p]) (c • R₂)) := by
      rw [smul_add, map_add, map_add]
      abel
    rw [e, smul_add, mul_comm, mul_smul, hx, smul_zero, zero_add, mul_comm, mul_smul, hy,
      smul_zero]
  zero_mem' := ⟨0, zero_mem _, 0, 1, one_pos, by simp⟩
  neg_mem' := by
    rintro x ⟨t, ht, R₁, i, hi, hx⟩
    refine ⟨-t, neg_mem ht, -R₁, i, hi, ?_⟩
    have e : -x - B.map (Algebra.ofId k ℂ_[p]) (-t) - B.map (Algebra.ofId k ℂ_[p]) (c • -R₁) =
        -(x - B.map (Algebra.ofId k ℂ_[p]) t - B.map (Algebra.ofId k ℂ_[p]) (c • R₁)) := by
      rw [smul_neg, map_neg, map_neg]
      abel
    rw [e, smul_neg, hx, neg_zero]

/-- **Theorem 4.3** (`thm:splitnorm`, draft §4 l.321–358). There is a Galois stable `W ⊆ L` with
`|W/(W ∩ pL)| = p^f`, the draft's `W` of l.37–50, such that for all `b, s ≥ 1` there is a
constant `C` with the following property. For all large `n` and all choices of `Z_n`, `C_n` and
of the Jacobians there is a finite set `S ⊆ B_n(k)` with `|S| ≤ C (1+n) p^{(f−1)n}` such that
for every `P ∈ J_{C_n}(k)`, `a_n π_{n,*} P ∈ ⟨S⟩ + p^{s−1} B_n(k)` up to torsion. See the module
docstring for the equivalence with the draft's logarithmic form.

Proof in the draft (l.335–358): choose `H` such that (eq:splittrace) of Lemma 4.1 gives valuation
at least `s` for differents above `H`, and take the list of (eq:splitnear) for the others. `V_n`
is spanned by the traces of `log h_n(Q')` for the lifts `Q'` of that list, and Lemma 4.2 bounds
the number of their orbits. Every closed point of `C_n` is handled by (eq:splittrace) or by
(eq:splitnear). Divisor representation with `o_n` gives all of `J_{C_n}(k)`, and a vector of
valuation at least `s` divided by `p^{s−1}` exponentiates to a point of `B_n(k)`. -/
theorem splitnorm (hk : ∀ x : k, x ≠ 0 → ∃ m : ℤ, ‖algebraMap k ℂ_[p] x‖ = (p : ℝ) ^ m)
    (hg : 2 ≤ (ofTC 𝒥.J).dimNat) (hp : 2 * (ofTC 𝒥.J).dimNat < p)
    (𝒢 : GoodModels 𝒥 z (placeSubring p (algebraMap k ℂ_[p]))) (hf : 0 < 𝒢.jac.pRank p) :
    ∃ W : Submodule ℤ_[p] (tate 𝒥 ℂ_[p] p),
      W ≤ connected 𝒥 z 𝒢 (comap_padicComplexInt p) p ∧
      (∀ σ : ℂ_[p] ≃ₐ[k] ℂ_[p], ∀ w ∈ W, galoisTate 𝒥 p σ w ∈ W) ∧
      Nat.card (W ⧸ ((p : ℤ_[p]) • connected 𝒥 z 𝒢 (comap_padicComplexInt p) p).comap
        W.subtype) = p ^ 𝒢.jac.pRank p ∧
      ∀ b s : ℕ, 1 ≤ b → 1 ≤ s → ∃ C n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (qZ : ZQuotient 𝒥 z 𝒢 ℂ_[p] (comap_padicComplexInt p) p b n)
          (𝒥Z : qZ.curve.AbelJacobiSystem) (Cn : SmoothProjCurve k)
          (e : Cn.toOver ≅ cover 𝒥 z (p ^ n)) (𝒥C : Cn.AbelJacobiSystem),
          ∃ S : Finset ((ofTC (imageAV qZ 𝒥Z W)).Point k),
            S.card ≤ C * (n + 1) * p ^ ((𝒢.jac.pRank p - 1) * n) ∧
            ∀ P : (ofTC 𝒥C.J).Point k, ∃ t ∈ AddSubgroup.closure (S : Set _),
              ∃ R : (ofTC (imageAV qZ 𝒥Z W)).Point k, ∃ m : ℕ, 0 < m ∧
                m • (AbelianVariety.pointHom
                    (𝒥C.pushforward 𝒥Z (e.hom ≫ qZ.π) ≫ imageProj qZ 𝒥Z W) k P -
                  t - p ^ (s - 1) • R) = 0 := by
  obtain ⟨W, hWL, hWσ, hWcard, hgood⟩ := splitgood p 𝒥 z hk hg hp 𝒢 hf
  refine ⟨W, hWL, hWσ, hWcard, fun b s hb hs ↦ ?_⟩
  obtain ⟨⟨E', hE', h𝒜⟩, D, -, C₁, htrace⟩ := hgood b hb
  have hp2 : p ≠ 2 := by omega
  obtain ⟨Q, hQ, n₁, hnear⟩ :=
    splitnear p 𝒥 z hk hg hp 𝒢 hf W hb hs ((D : ℝ) * (((s - 1 : ℕ) : ℝ) + C₁))
  obtain ⟨C₂, hcount⟩ := splitcount p 𝒥 z hk hg hp 𝒢 hf hb Q hQ
  refine ⟨C₂, max n₁ b, fun n hn qZ 𝒥Z Cn e 𝒥C ↦ ?_⟩
  have hbn : b ≤ n := le_of_max_le_right hn
  have hn₁ : n₁ ≤ n := le_of_max_le_left hn
  obtain ⟨R, hRcard, hR⟩ := hcount n hbn qZ
  obtain ⟨𝒜, -⟩ := h𝒜 n hbn qZ 𝒥Z
  choose τ hτ using fun r : SAV.spec k ℂ_[p] ⟶ qZ.curve.toOver ↦
    splitnorm_orbitTrace p (ofTC (imageAV qZ 𝒥Z W)) (nearMap qZ 𝒥Z W) r
  classical
  refine ⟨R.image τ, Finset.card_image_le.trans hRcard, fun P ↦ ?_⟩
  let G := nearSubgroup p (ofTC (imageAV qZ 𝒥Z W)) (R.image τ : Set _) (p ^ (s - 1))
  have hmap (K : IntermediateField k ℂ_[p]) (y : SAV.spec k K ⟶ qZ.curve.toOver) :
      (ofTC (imageAV qZ 𝒥Z W)).map K.val (nearPoint qZ 𝒥Z W y) =
        nearPoint qZ 𝒥Z W (SAV.specMap K.val ≫ y) :=
    congrArg Additive.ofMul (Category.assoc _ _ _).symm
  -- Every closed point is handled by (eq:splittrace) or by (eq:splitnear).
  have hmem (K : IntermediateField k ℂ_[p]) (hK : FiniteDimensional k K)
      (x : SAV.spec k K ⟶ cover 𝒥 z (p ^ n)) :
      pointTrace p (ofTC (imageAV qZ 𝒥Z W)) K (nearPoint qZ 𝒥Z W (x ≫ qZ.π)) ∈ G := by
    by_cases hfar : (D : ℝ) * (((s - 1 : ℕ) : ℝ) + C₁) ≤ different p k K
    · obtain ⟨Q₀, j, hj, h0⟩ :=
        htrace (s - 1) n hbn qZ 𝒥Z K hK hfar (nearPoint qZ 𝒥Z W (x ≫ qZ.π))
      exact ⟨0, zero_mem _, Q₀, j, hj, by rwa [map_zero, sub_zero]⟩
    obtain ⟨q, hq, Q', hQ'q, y, hy, m, hm, hmy⟩ :=
      hnear n hbn hn₁ qZ 𝒥Z E' hE' 𝒜 K hK (not_le.mp hfar).le x
    obtain ⟨σ, r, hr, hσ⟩ := hR (SAV.specMap (maxUnramified p k K).val ≫ Q')
      (by rw [Category.assoc, hQ'q]; exact hq)
    have hle : maxUnramified p k K ≤ K :=
      IntermediateField.adjoin_le_iff.mpr Set.inter_subset_left
    have hK₀ : SAV.specMap K.val ≫ SAV.specMap (IntermediateField.inclusion hle) ≫ Q' =
        SAV.specMap (maxUnramified p k K).val ≫ Q' := by
      rw [← Category.assoc, ← SAV.specMap_comp, show K.val.comp (IntermediateField.inclusion hle) =
        (maxUnramified p k K).val from AlgHom.ext fun _ ↦ rfl]
    obtain ⟨N, -, hN⟩ := hτ r K hK _ σ (hK₀.trans hσ)
    have hN' : pointTrace p (ofTC (imageAV qZ 𝒥Z W)) K
        (nearPoint qZ 𝒥Z W (SAV.specMap (IntermediateField.inclusion hle) ≫ Q')) =
        N • (ofTC (imageAV qZ 𝒥Z W)).map (Algebra.ofId k ℂ_[p]) (τ r) := hN
    obtain ⟨R', j, hj, hR'⟩ := splitnorm_nearTrace p hp2 (ofTC (imageAV qZ 𝒥Z W)) E' hE' 𝒜 K hK
      (nearPoint qZ 𝒥Z W (x ≫ qZ.π) -
        nearPoint qZ 𝒥Z W (SAV.specMap (IntermediateField.inclusion hle) ≫ Q')) y hy s m hm
      (by rw [map_sub, hmap, hmap, hK₀]; exact hmy)
    refine ⟨N • τ r, nsmul_mem (AddSubgroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem τ hr))) N, R', j, hj, ?_⟩
    rwa [map_sub, hN', ← map_nsmul] at hR'
  -- Divisor representation with `o_n` gives all of `J_{C_n}(k)`.
  obtain ⟨N, K, hK, x, c, hsum⟩ := splitnorm_closedPoints p 𝒥 z 𝒢 W qZ 𝒥Z Cn e 𝒥C P
  have hP : (ofTC (imageAV qZ 𝒥Z W)).map (Algebra.ofId k ℂ_[p])
      (AbelianVariety.pointHom (𝒥C.pushforward 𝒥Z (e.hom ≫ qZ.π) ≫ imageProj qZ 𝒥Z W) k P) ∈
        G := by
    rw [hsum]
    exact G.sum_mem fun i _ ↦ G.zsmul_mem (hmem (K i) (hK i) (x i)) (c i)
  obtain ⟨t, ht, R', j, hj, h0⟩ := hP
  refine ⟨t, ht, R', j, hj, (ofTC (imageAV qZ 𝒥Z W)).map_injective (Algebra.ofId k ℂ_[p]) ?_⟩
  rwa [map_zero, map_nsmul, map_sub, map_sub]

end SectionConjecture.SplitLocal
