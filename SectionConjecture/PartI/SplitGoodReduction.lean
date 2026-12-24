import SectionConjecture.PartI.SplitIsogeny
import SectionConjecture.Standard.GoodReductionFactor
import SectionConjecture.AbelianVarieties.GoodReductionHom

/-!
# Good reduction of `B_n` from the covers `D_{χ,n}` (step C of Lemma 4.1)

Step C of the proof of Lemma 4.1 (`lem:splitgood`, #871; plan on #716), splitlocal.tex l.158–177:
"The good reduction criterion now gives good reduction of `B_n` over `E'`." In the setting of
`PartI/SplitIsogeny.lean`, over a discrete valuation ring `O`: if the Jacobians of the
`D_{χ,n}` have good models over `O`, then so does `B_n`, and `t_χ = q_{χ,*} i_n` and
`s_χ = a_n q_χ^*` extend uniquely to the good models.

The proof combines (eq:splitisog) (`splitisog`), the standard result S2
(`Standard.hasGoodReduction_of_sum_comp_eq`) and the Néron property
(`GoodModel.existsUnique_isExtension`). Lemma 4.1 applies this over `E'` (`k := E'`,
`O := O_{E'}`), where the covers `D_χ` are defined.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace SectionConjecture.SplitIsog

open LocalCover SplitLocal

variable {k : Type} [Field k] {X : SmoothProjCurve k} {𝒥 : X.AbelJacobiSystem} {z : X.Point k}
  {O : ValuationSubring k} {𝒢 : GoodModels 𝒥 z O}
  {Ω : Type} [Field Ω] [Algebra k Ω] {V : ValuationSubring Ω}
  {hV : V.comap (algebraMap k Ω) = O} {p : ℕ} [Fact p.Prime] {b n : ℕ}

/-- The factor `(|A| / p^b) |W/(W ∩ pL)|` of (eq:splitisog) is positive once some row is
selected: a selected row is nonzero on some `p^{b-1} a`, so `a ∈ A` has order `p^b`. -/
theorem splitisog_factor_pos [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (hb : 1 ≤ b)
    {W : Submodule ℤ_[p] (tate 𝒥 Ω p)} (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    {R : Finset (Row 𝒢 hV p b n)} (hR : RowCharacters.IsOrbitReps (wSel 𝒢 hV p b n W) R)
    (hR0 : R.Nonempty) :
    0 < Nat.card (connQuot 𝒢 hV p b n) / p ^ b * Nat.card (wImage 𝒢 hV p b n W) := by
  have hp : p.Prime := Fact.out
  obtain ⟨χ, hχ⟩ := hR0
  obtain ⟨w, hw, hχw⟩ := hR.selected χ hχ
  obtain ⟨a, rfl⟩ := exists_eq_pow_smul_of_mem_wSel hWL hw
  have ha : addOrderOf a = p ^ b := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    refine addOrderOf_eq_prime_pow (fun h => hχw ?_) (pow_smul_connQuot a)
    rw [Nat.add_sub_cancel, h, map_zero]
  have hdvd : p ^ b ∣ Nat.card (connQuot 𝒢 hV p b n) := ha ▸ addOrderOf_dvd_natCard a
  have hpos : 0 < Nat.card (connQuot 𝒢 hV p b n) := Nat.card_pos
  refine Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (pow_pos hp.pos b)) Nat.card_pos

/-- **Step C of Lemma 4.1** (splitlocal.tex l.158–177). In the setting of `splitisog`, over a
discrete valuation ring `O` and for a nonempty set `R` of rows: if the Jacobians of the
`D_{χ,n}`, `χ ∈ R`, have good models `𝒟 χ` over `O`, then `B_n` has a good model `ℬ` over `O`,
and `t_χ : B_n → J_{D_{χ,n}}` and `s_χ : J_{D_{χ,n}} → B_n` extend uniquely to homomorphisms
between `ℬ` and `𝒟 χ`. -/
theorem exists_goodModel_imageAV [IsDiscreteValuationRing O] [PerfectField k]
    [Finite (levelQuot 𝒥 z 𝒢 hV p b n)] (hb : 1 ≤ b)
    (qZ : ZQuotient 𝒥 z 𝒢 Ω hV p b n) (𝒥Z : qZ.curve.AbelJacobiSystem)
    (W : Submodule ℤ_[p] (tate 𝒥 Ω p)) (hWL : W ≤ connected 𝒥 z 𝒢 hV p)
    (hfaith : ∀ x ∈ connQuot 𝒢 hV p b n, deckQuot qZ x = 0 → x = 0)
    (R : Finset (Row 𝒢 hV p b n)) (hR : RowCharacters.IsOrbitReps (wSel 𝒢 hV p b n W) R)
    (hR0 : R.Nonempty)
    (qD : ∀ χ : R, CoverQuotient 𝒥 z Ω (p ^ n) (rowSubgroup χ.1))
    (𝒥D : ∀ χ : R, (qD χ).curve.AbelJacobiSystem)
    (hE : ∃ e : AbelianVariety.End 𝒥Z.J,
      AbelianVariety.End.baseChange 𝒥Z.J Ω e = projectorNum qZ 𝒥Z W)
    (hq : ∀ χ : R, ∃ g : (𝒥D χ).J ⟶ 𝒥Z.J,
      AbelianVariety.Hom.baseChange g Ω = rowPullbackΩ qZ 𝒥Z (qD χ) (𝒥D χ))
    (𝒟 : ∀ χ : R, (ofTC (𝒥D χ).J).GoodModel O) :
    ∃ ℬ : (ofTC (imageAV qZ 𝒥Z W)).GoodModel O, ∀ χ : R,
      (∃! F, ℬ.IsExtension (𝒟 χ) (rowPush qZ 𝒥Z W (qD χ) (𝒥D χ)) F) ∧
      (∃! G, (𝒟 χ).IsExtension ℬ (rowPull qZ 𝒥Z W (qD χ) (𝒥D χ)) G) := by
  obtain ⟨ℬ⟩ := Standard.hasGoodReduction_of_sum_comp_eq O
    (fun χ : R => rowPush qZ 𝒥Z W (qD χ) (𝒥D χ)) (fun χ : R => rowPull qZ 𝒥Z W (qD χ) (𝒥D χ))
    (splitisog_factor_pos hb hWL hR hR0)
    (splitisog hb qZ 𝒥Z W hWL hfaith R hR qD 𝒥D hE hq) fun χ => ⟨𝒟 χ⟩
  exact ⟨ℬ, fun χ => ⟨ℬ.existsUnique_isExtension (𝒟 χ) _,
    (𝒟 χ).existsUnique_isExtension ℬ _⟩⟩

end SectionConjecture.SplitIsog
