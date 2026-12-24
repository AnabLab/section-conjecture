import SectionConjecture.Phase2.HighScales
import SectionConjecture.AbelianVarieties.Subvariety.Image
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.Cube.Product
import SectionConjecture.LogBound.Extension.Hom
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Eliminating a bounded factor

A nonzero endomorphism with bounded heights would yield a bounded
positive-dimensional quotient in §2 of the abelian Zilber–Pink preprint.
After ruling this out we round the remaining scales to positive integers.
-/

open CategoryTheory Limits AlgebraicGeometry SAV Filter OAI.NumberTheory.Transcendence
open scoped Topology MonObj

noncomputable section

namespace SectionConjecture.Phase2

open AV

variable {k : Type} [Field k] {G : AbVar k}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedSpace ℝ V] in
/-- A nonzero algebraic endomorphism with bounded norm along a sequence
gives a positive-dimensional quotient of bounded Weil height. The quotient
uses the projective embedding induced on the image of the endomorphism. -/
theorem exists_heightQuotient_of_bounded_endo [CharZero k] [IsAlgClosed k]
    (x : ℕ → G.Point k) (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (e : G.Point k →+ G.Point k) (he : Represented e) (hne : e ≠ 0)
    (C : ℝ) (hC : ∀ i, ‖h (e (x i))‖ ≤ C) :
    ∃ (Q : HeightQuotient G) (M : ℝ), ∀ i, Q.height (x i) ≤ M := by
  obtain ⟨f, hf⟩ := he
  obtain ⟨H, hH⟩ := image_subgroup f hf
  have : IsReduced G.sch.left := inferInstanceAs (IsReduced G.toTC.toScheme)
  obtain ⟨q, hq⟩ := H.lift_of_range f (hH ▸ Set.Subset.rfl)
  let q' : G.sch ⟶ H.variety.sch := q
  let eval (y : G.Point k) : H.variety.Point k := Additive.ofMul (Additive.toMul y ≫ q')
  have heval (y : G.Point k) : H.embed (eval y) = e y := by
    change Additive.ofMul (Additive.toMul y ≫ q ≫ H.inclusion) = e y
    rw [hq]
    exact (congrArg Additive.ofMul (hf y)).symm
  let u : G.Point k →+ H.variety.Point k :=
    AddMonoidHom.mk' eval fun y z => H.embed_injective (by
      rw [heval, map_add H.embed, heval, heval, map_add e])
  have hMon : IsMonHom q' :=
    LogBound.Vertical.mon_of_points q' u (fun _ => rfl)
  have hsurj : Function.Surjective q'.left := by
    intro z
    obtain ⟨a, ha⟩ := hH ▸ H.inclusion_mem z
    refine ⟨a, H.inclusion.left.isClosedEmbedding.injective ?_⟩
    change (q ≫ H.inclusion).left a = H.inclusion.left z
    rw [hq]
    exact ha
  have hpos : 0 < H.variety.dim := by
    by_contra! hdim
    obtain ⟨y, hy⟩ := Function.ne_iff.mp (show (e : G.Point k → G.Point k) ≠ 0 from
      fun hz => hne (AddMonoidHom.ext (congrFun hz)))
    have hy' : eval y ≠ 0 := by
      intro hz
      exact hy (by rw [← heval y, hz, map_zero]; rfl)
    let X := H.variety.sch.left
    have : IrreducibleSpace X := inferInstanceAs (IrreducibleSpace H.variety.toTC.toScheme)
    have hgen (z : H.variety.Point k) : image z = genericPoint X := by
      have hco : Order.coheight (image z) = 0 := by
        apply le_antisymm _ bot_le
        exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim (image z)).trans hdim
      have hs : genericPoint X ⤳ image z := genericPoint_specializes _
      exact (Specializes.antisymm ((Order.coheight_eq_zero.mp hco) hs) hs).eq
    exact hy' (image_injective ((hgen (eval y)).trans (hgen 0).symm))
  obtain ⟨σ, hσ, L, s, hs, himm, c, hc, hcmp⟩ := hh
  let : Finite σ := hσ
  let p := H.varietyInclusion.left
  have : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion H.inclusion.left)
  let t (j : σ) := p.rawMap (s j)
  let ht : (p.lineMap L).Generates t := hs.pull p
  have hcomp : prod.lift H.variety.sch.hom ht.hom = p ≫ prod.lift G.sch.hom hs.hom := by
    rw [show ht.hom = p ≫ hs.hom from hs.pull_hom p]
    apply prod.hom_ext <;> simp [p, H.varietyInclusion.w]
  have himm' : IsImmersion (prod.lift H.variety.sch.hom ht.hom) := by
    rw [hcomp]
    let := himm
    infer_instance
  let Q : HeightQuotient G := ⟨H.variety, hpos, q', hMon, hsurj, σ, hσ, p.lineMap L, t, ht, himm'⟩
  refine ⟨Q, c * (1 + C ^ 2), fun i => ?_⟩
  change weilHeight t (eval (x i)) ≤ _
  rw [show weilHeight t (eval (x i)) = weilHeight s (H.embed (eval (x i))) from
    weilHeight_pull' s H.varietyInclusion _, heval]
  refine (hcmp _).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ 1) hc.le)
  exact pow_le_pow_left₀ (norm_nonneg _) (hC i) _

/-- The real-scale decomposition of §2, `lemma:height-decomposition`, on a
subsequence. Its projection identities are those of the product isogeny
after a common denominator is cleared. At most the first factor has scale
one and bounded norm. The other scales diverge and satisfy nondegeneracy. -/
structure HeightDecomposition (x : ℕ → G.Point k) (h : G.Point k →+ V) where
  s : ℕ
  nonempty : 0 < s
  e : Fin s → (G.Point k →+ G.Point k)
  represented : ∀ l, Represented (e l)
  ne : ∀ l, e l ≠ 0
  m : ℕ
  pos : 0 < m
  sum : ∑ l, e l = m • AddMonoidHom.id _
  square : ∀ l, (e l).comp (e l) = m • e l
  disjoint : ∀ j l, j ≠ l → (e j).comp (e l) = 0
  low : Option (Fin s)
  low_first : ∀ l, low = some l → l.val = 0
  r : ℕ → Fin s → ℝ
  one_le : ∀ i l, 1 ≤ r i l
  low_scale : ∀ l, low = some l → ∀ i, r i l = 1
  grows : ∀ l, low ≠ some l → Tendsto (fun i => r i l) atTop atTop
  separated : ∀ j l, j < l → Tendsto (fun i => r i j / r i l) atTop (𝓝 0)
  bounded : ∀ g : G.Point k →+ G.Point k, Represented g →
    ∃ C : ℝ, ∀ i l, ‖h (g (e l (x i)))‖ / r i l ≤ C
  lower : ∀ l, low ≠ some l → ∀ g : G.Point k →+ G.Point k, Represented g →
    g.comp (e l) ≠ 0 → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ i in atTop, c ≤ ‖h (g (e l (x i)))‖ / r i l

namespace HeightDecomposition

variable {x : ℕ → G.Point k} {h : G.Point k →+ V} (D : HeightDecomposition x h)

omit [NormedSpace ℝ V] in
/-- A bounded projection contradicts divergence on every positive-dimensional
quotient. The argument applies after any strictly increasing extraction. -/
theorem low_eq_none [CharZero k] [IsAlgClosed k] (hh : IsHeightNorm h)
    (hdiv : ∀ Q : HeightQuotient G, Tendsto (fun i => Q.height (x i)) atTop atTop) :
    D.low = none := by
  cases hlow : D.low with
  | none => rfl
  | some l =>
    obtain ⟨C, hC⟩ := D.bounded (AddMonoidHom.id _) Represented.id
    have hb (i : ℕ) : ‖h (D.e l (x i))‖ ≤ C := by
      simpa only [D.low_scale l hlow i, div_one, AddMonoidHom.id_apply] using hC i l
    obtain ⟨Q, M, hM⟩ :=
      exists_heightQuotient_of_bounded_endo x h hh (D.e l) (D.represented l) (D.ne l) C hb
    have hm := (tendsto_atTop.mp (hdiv Q)) (M + 1)
    obtain ⟨i, hi⟩ := hm.exists
    linarith [hM i]

private theorem ceil_bounds {r : ℝ} (hr : 1 ≤ r) :
    r ≤ (⌈r⌉₊ : ℝ) ∧ (⌈r⌉₊ : ℝ) ≤ 2 * r := by
  refine ⟨Nat.le_ceil r, ?_⟩
  have ht := Nat.ceil_lt_add_one (show 0 ≤ r by linarith)
  linarith

/-- If no factor is bounded, all the rounded scales diverge. -/
def toHighScalesOfNone (hnone : D.low = none) : HighScales x h := by
  let R (i : ℕ) (l : Fin D.s) := ⌈D.r i l⌉₊
  have hb (i : ℕ) (l : Fin D.s) :=
    ceil_bounds (D.one_le i l)
  have hp (i : ℕ) (l : Fin D.s) : 0 < D.r i l := lt_of_lt_of_le zero_lt_one (D.one_le i l)
  have hR (i : ℕ) (l : Fin D.s) : 0 < (R i l : ℝ) := (hp i l).trans_le (hb i l).1
  have hl (l : Fin D.s) : D.low ≠ some l := by simp [hnone]
  refine ⟨D.s, D.nonempty, D.e, D.represented, D.ne, D.m, D.pos, D.sum, D.square,
    D.disjoint, R, fun i l => by exact_mod_cast hR i l, ?_, ?_, ?_, ?_⟩
  · intro l
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [tendsto_atTop.mp (D.grows l (hl l)) (n : ℝ)] with i hi
    exact_mod_cast hi.trans (hb i l).1
  · intro j l hjl
    have hzero : Tendsto (fun i => 2 * (D.r i j / D.r i l)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (D.separated j l hjl)
    refine squeeze_zero (fun i => by positivity) (fun i => ?_) hzero
    rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg (by norm_num) (hp i j).le)
      (hb i j).2 (hp i l) (hb i l).1
  · intro g hg
    obtain ⟨C, hC⟩ := D.bounded g hg
    refine ⟨C, fun i l => ?_⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR i l).le), ← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (hp i l) (hb i l).1).trans (hC i l)
  · intro l g hg hne
    obtain ⟨c, hc, h⟩ := D.lower l (hl l) g hg hne
    refine ⟨c / 2, by positivity, ?_⟩
    filter_upwards [h] with i hi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR i l).le), ← div_eq_inv_mul]
    rw [le_div_iff₀ (hp i l)] at hi
    exact (le_div_iff₀ (hR i l)).mpr (by
      have hmul := mul_le_mul_of_nonneg_left (hb i l).2 (by positivity : 0 ≤ c / 2)
      linarith)

/-- If all quotient heights diverge, round the real scales up to positive
integers. This is the scale conversion for the all-high case of §2. -/
def toHighScales [CharZero k] [IsAlgClosed k] (hh : IsHeightNorm h)
    (hdiv : ∀ Q : HeightQuotient G, Tendsto (fun i => Q.height (x i)) atTop atTop) :
    HighScales x h :=
  D.toHighScalesOfNone (D.low_eq_none hh hdiv)

end HeightDecomposition

/-- The general decomposition may choose a subsequence and may contain
a low factor. Divergence on all quotients gives the integer-scale all-high
decomposition along the same subsequence. -/
theorem exists_highScales_of_decomposition [CharZero k] [IsAlgClosed k]
    (x : ℕ → G.Point k) (h : G.Point k →+ V) (hh : IsHeightNorm h)
    (hdiv : ∀ Q : HeightQuotient G, Tendsto (fun i => Q.height (x i)) atTop atTop)
    (hex : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HeightDecomposition (x ∘ φ) h)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (HighScales (x ∘ φ) h) := by
  obtain ⟨φ, hφ, ⟨D⟩⟩ := hex
  exact ⟨φ, hφ, ⟨D.toHighScales hh
    (fun Q => (hdiv Q).comp hφ.tendsto_atTop)⟩⟩

end SectionConjecture.Phase2
