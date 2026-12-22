import SectionConjecture.LogBound.Statement
import SectionConjecture.Inputs.AbelianZP
import SectionConjecture.AbelianVarieties.Subvariety.SliceCoset
import SectionConjecture.AbelianVarieties.Subvariety.Frame
import SectionConjecture.AbelianVarieties.Subvariety.Slice
import SectionConjecture.AbelianVarieties.RationalPoints
import SectionConjecture.AbelianVarieties.PointTrdeg
import SectionConjecture.AbelianVarieties.PowerLog
import SectionConjecture.AbelianVarieties.ProductField
import SectionConjecture.AbelianVarieties.Local.Additive
import SectionConjecture.PartI.GenericRank
import SectionConjecture.PartI.TangentIdeal
import SectionConjecture.PartI.ZPOpen

/-!
# Draft Proposition 7.4 (`prop:omit`) over `ℚ̄`

The draft states Proposition 7.4 for an abelian variety `B/ℚ`, a basis `P` of
`B(ℚ)` modulo torsion and the defect `δ_p(B/ℚ)`. The proof takes place over `ℚ̄`
and uses only the following.
* `P` is a tuple of algebraic points.
* At `p` the logarithms of `P` span a space of dimension `r_* = dim B − δ_p`.
* `δ_p > 2e`, that is `r_* + 2e < dim B`.

We state that form here, over `k ≅ ℚ̄`, for an arbitrary tuple `P`. The draft's
replacement of `P` by a multiple lying in `H` happens inside the proof. The
passage from `δ_p(B/ℚ)` to the rank at `p` is a separate step.

The proof follows the draft.
* `H` is the connected cyclic subgroup of `y = (P i)` in `B^s`, and `Y = N • y ∈ H`.
* A frame `(bH, MH)` of `Lie H` (`Subvariety.full_log_frame`) writes every
  logarithm of `Y` through `d ≤ dim H` coordinates. This uses that the
  logarithm of `Y` kills the functions vanishing on `H`
  (`HasLog.eq_zero_of_mem_subvariety`).
* (L) at `p` for the singleton `{Y}` makes those `d` coordinates algebraically
  independent. So the rank of the logarithms of `P` at any prime is at most
  the rank at `p`, which is at most `r` (`rank_sum_smul_le`).
* Lemma 7.3 inside `H × B` for the slice `{Y} × U` (`lem_zpopen_in`,
  `noProperTorsionCosetIn_slice`) gives the open `V°`, and `Z` is the part of
  `U` outside it.
* (L) at `ℓ` on `V°` gives `d + r + e + 1 ≤ trdeg`. The count
  `trdeg_le_of_mem_span_of_le` with `trdeg_coords_le` gives `trdeg ≤ e + d + r`.
-/

open SAV

namespace SectionConjecture.PartI

open AV

variable {k : Type} [Field k]

/-- The differences of `U` generate `B`: no translate of a proper abelian
subvariety contains the algebraic points of `U`. -/
def DifferencesGenerate (B : AbVar k) (U : Set B.sch.left) : Prop :=
  ∀ (C : Subvariety B) (u : B.Point k),
    (∀ x : B.Point k, image x ∈ U → x - u ∈ C.points) → B.dim ≤ C.dim

/-- (7.lincut) in one origin chart. The logarithm of the local point `Q` lies
in the span, over the field of `Q`, of the logarithms of the algebraic points
`P i`. -/
def LogInSpan {L : Type} [Field L] [Algebra k L] [TopologicalSpace L] {B : AbVar k} {s : ℕ}
    (P : Fin s → B.Point k) (Q : B.Point L) : Prop :=
  ∃ (O : OriginChart B) (z : Fin s → O.R → L) (w : O.R → L),
    (∀ i, O.HasLog (B.map (Algebra.ofId k L) (P i)) (z i)) ∧ O.HasLog Q w ∧
      w ∈ Submodule.span L (Set.range z)

/-- In every origin chart, the logarithms of `P` at `p` exist and span a space
of dimension at most `r` over `PadicAlgCl p`. With `r = dim B − δ_p` this is
(7.rankcut). -/
def LogRankLE (p : ℕ) [Fact p.Prime] [Algebra k (PadicAlgCl p)] {B : AbVar k} {s : ℕ}
    (P : Fin s → B.Point k) (r : ℕ) : Prop :=
  ∀ O : OriginChart B, ∃ z : Fin s → O.R → PadicAlgCl p,
    (∀ i, O.HasLog (B.map (Algebra.ofId k (PadicAlgCl p)) (P i)) (z i)) ∧
      Module.finrank (PadicAlgCl p) (Submodule.span (PadicAlgCl p) (Set.range z)) ≤ r


section Helpers

open IntermediateField

/-- Restricting `s` vectors to finitely many coordinates does not raise the
dimension of their span. -/
theorem rank_restrict_le {L X : Type} [Field L] {s d : ℕ} (z : Fin s → X → L) (b : Fin d → X) :
    (Matrix.of fun j i => z i (b j)).rank ≤
      Module.finrank L (Submodule.span L (Set.range z)) := by
  rw [Matrix.rank_eq_finrank_span_cols]
  let f : (X → L) →ₗ[L] (Fin d → L) := LinearMap.funLeft L L b
  have hcols : Set.range (Matrix.of fun j i => z i (b j)).col = f '' Set.range z := by
    ext v
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, rfl⟩
  rw [hcols, Submodule.span_image]
  have : Module.Finite L (Submodule.span L (Set.range z)) :=
    FiniteDimensional.span_of_finite L (Set.finite_range z)
  exact Submodule.finrank_map_le f _

/-- Cancelling a finite summand in the extended dimension type. -/
theorem le_of_add_le_add_natCast {m e : ℕ} {a : WithBot ℕ∞}
    (h : ((m + e : ℕ) : WithBot ℕ∞) ≤ a + e) : (m : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot => simp at h
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact le_top.trans_eq rfl
    | coe a =>
      have h' : m + e ≤ a + e := by exact_mod_cast h
      exact_mod_cast (by omega : m ≤ a)


/-- The successor of a natural number below an extended dimension is still
below it. -/
theorem natCast_succ_le_of_lt {n : ℕ} {a : WithBot ℕ∞} (h : (n : WithBot ℕ∞) < a) :
    ((n + 1 : ℕ) : WithBot ℕ∞) ≤ a := by
  induction a using WithBot.recBotCoe with
  | bot => exact absurd h (not_lt_bot)
  | coe a =>
    induction a using ENat.recTopCoe with
    | top => exact le_top.trans_eq rfl
    | coe a =>
      have h' : n < a := by exact_mod_cast h
      exact_mod_cast (by omega : n + 1 ≤ a)

theorem trdeg_mono {k L : Type} [Field k] [Field L] [Algebra k L]
    {E F : IntermediateField k L} (h : E ≤ F) : Algebra.trdeg k E ≤ Algebra.trdeg k F :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective

variable {k : Type} [Field k] {B : AbVar k}

/-- The logarithm of `N • P` in the power chart, from logarithms of the
coordinates `P i`. -/
theorem exists_powerLog {L : Type} [NormedField L] [Algebra k L] (O : OriginChart B) {s : ℕ}
    (P : Fin s → B.Point k) (z : Fin s → O.R → L)
    (hz : ∀ i, O.HasLog (B.map (Algebra.ofId k L) (P i)) (z i)) (N : ℕ) :
    ∃ Z : (O.power s).R → L,
      (O.power s).HasLog ((B.power s).map (Algebra.ofId k L) (powerPoint fun i => N • P i)) Z ∧
        ∀ i r, Z (O.coordinate s i r) = N • z i r := by
  obtain ⟨Z, hZ, hc, -⟩ := OriginChart.HasLog.power (O := O)
    (x := fun i => B.map (Algebra.ofId k L) (N • P i)) (z := fun i => N • z i)
    (fun i => by rw [map_nsmul]; exact OriginChart.HasLog.nsmul (hz i) N)
  refine ⟨Z, ?_, fun i r => by simpa using hc i r⟩
  rw [map_powerPoint]
  exact hZ

/-- The common `k`-matrices of Proposition 7.4: the coordinates on `bB` of the
logarithms of `P`, expressed through the frame `(bH, MH)` of `H`. -/
noncomputable def frameMatrix (O : OriginChart B) (s N : ℕ) {d dB : ℕ}
    (MH : Fin d → (O.power s).R → k) (bB : Fin dB → O.R) : Fin d → Matrix (Fin dB) (Fin s) k :=
  fun t => Matrix.of fun j i => MH t (O.coordinate s i (bB j)) / N

theorem logMatrix_eq [CharZero k] {L : Type} [Field L] [Algebra k L] (O : OriginChart B)
    {s N d dB : ℕ} (hN : 0 < N) (z : Fin s → O.R → L) (Z : (O.power s).R → L)
    (hc : ∀ i r, Z (O.coordinate s i r) = N • z i r) (bH : Fin d → (O.power s).R)
    (MH : Fin d → (O.power s).R → k) (hZ : ∀ x, Z x = ∑ t, Z (bH t) * algebraMap k L (MH t x))
    (bB : Fin dB → O.R) :
    (Matrix.of fun j i => z i (bB j)) =
      ∑ t, Z (bH t) • (frameMatrix O s N MH bB t).map (algebraMap k L) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hN' : (N : L) ≠ 0 := by exact_mod_cast hN.ne'
  ext j i
  have h := hc i (bB j)
  rw [hZ, nsmul_eq_mul] at h
  simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    frameMatrix, map_div₀, map_natCast]
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div, h, mul_div_cancel_left₀ _ hN']

end Helpers

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

/-- **Proposition 7.4** (`prop:omit`), over `ℚ̄`. Let `U ⊆ B` be closed and
irreducible of dimension `e`, with differences generating `B`, and suppose the
logarithms of `P` at `p` have rank `r` with `r + 2e < dim B`. Then a proper
closed `Z ⊊ U` contains every local point `Q ∈ U`, at every odd prime `ℓ` and
for every embedding, whose logarithm lies in the span of the logarithms of `P`
over the field of `Q`. -/
theorem prop_omit (hL : LogBound) (hZP : Inputs.RelativeAbelianZP) (B : AbVar k) {s : ℕ}
    (P : Fin s → B.Point k) (U : Set B.sch.left) (hU : IsClosed U) (hirr : IsIrreducible U)
    {e : ℕ} (he : topologicalKrullDim U = e) (hgen : DifferencesGenerate B U)
    (p : ℕ) [Fact p.Prime] (hp : Odd p) [Algebra k (PadicAlgCl p)] {r : ℕ}
    (hr : LogRankLE p P r) (hδ : ((r + 2 * e : ℕ) : WithBot ℕ∞) < B.dim) :
    ∃ Z : Set B.sch.left, IsClosed Z ∧ Z ⊆ U ∧ Z ≠ U ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], Odd ℓ → ∀ [Algebra k (PadicAlgCl ℓ)]
        (Q : B.Point (PadicAlgCl ℓ)), image Q ∈ U → LogInSpan P Q → image Q ∈ Z := by
  classical
  -- `H` is the connected cyclic subgroup of the tuple. A multiple `Y` lies in it.
  obtain ⟨N, hN, hNH⟩ := cyclic_inDivisionHull (powerPoint P)
  set H := cyclicSubvariety (powerPoint P) with hHdef
  set Y : (B.power s).Point k := powerPoint fun i => N • P i with hYdef
  have hY : Y = N • powerPoint P := powerPoint_smul P N
  have hYH : Y ∈ H.points := hY ▸ hNH
  have hdimY : H.dim = cyclicDim Y := by
    rw [hHdef, cyclicSubvariety_dim, hY, cyclicDim_nsmul _ hN]
  -- Lemma 7.3 inside `H × B` for the slice `{Y} × U`.
  obtain ⟨W, hWo, hWV, hW⟩ := lem_zpopen_in hZP (H.prodWhole B) (sliceSet Y U)
    (sliceSet_subset hYH U) (sliceSet_closed Y hU) (sliceSet_irreducible Y hirr)
    (noProperTorsionCosetIn_slice hdimY.le hU hirr hgen)
  refine ⟨U ∩ (slice Y B).left ⁻¹' Wᶜ,
    hU.inter (hWo.isClosed_compl.preimage (slice Y B).left.continuous),
    Set.inter_subset_left, ?_, ?_⟩
  · obtain ⟨_, hw, u, hu, rfl⟩ := hWV
    intro hZU
    have hu' : u ∈ U ∩ (slice Y B).left ⁻¹' Wᶜ := by rw [hZU]; exact hu
    exact hu'.2 hw
  intro ℓ _ hℓ _ Q hQU hspan
  refine ⟨hQU, fun hQW => ?_⟩
  obtain ⟨O, zℓ, w, hzℓ, hw, hwspan⟩ := hspan
  -- Frames for `H` in the power chart and for `B` in `O`.
  obtain ⟨d, hdH, bH, MH, hframeH⟩ := H.full_log_frame (O.power s)
  obtain ⟨dB, -, bB, MB, hframeB⟩ := (Subvariety.whole B).full_log_frame O
  -- At `p`: (L) for the single point `Y` makes the frame coordinates generic.
  obtain ⟨zp, hzp, hrank⟩ := hr O
  obtain ⟨Zp, hZp, hcp⟩ := exists_powerLog O P zp hzp N
  have hZpH := hframeH hZp fun r hr =>
    OriginChart.HasLog.eq_zero_of_mem_subvariety hYH hZp hr
  obtain ⟨C', f₀, hf₀⟩ := exists_chart Y
  have hindep : AlgebraicIndependent k fun t => Zp (bH t) := by
    apply algebraicIndependent_of_le_trdeg
    have hLp := hL k (B.power s) {image Y} d (isClosed_image Y).isLocallyClosed
      (fun b hb => by
        rw [Set.mem_singleton_iff] at hb
        rw [image_injective hb, ← hdimY]
        exact hdH)
      p hp ((B.power s).map (Algebra.ofId k (PadicAlgCl p)) Y)
      (by rw [image_map]; exact Set.mem_singleton _)
    refine (hLp C' ((Algebra.ofId k (PadicAlgCl p)).comp f₀) (by rw [← Chart.map_point, hf₀])
      (O.power s) Zp hZp).trans (trdeg_mono ?_)
    refine jointField_le.mpr ⟨fun r => IntermediateField.algebraMap_mem _ (f₀ r), fun x => ?_⟩
    rw [hZpH x]
    exact sum_mem fun t _ => mul_mem (IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩)
      (IntermediateField.algebraMap_mem _ _)
  -- At `ℓ`: the coordinates of the logarithms of `P` on `bB`, and their rank.
  obtain ⟨Zℓ, hZℓ, hcℓ⟩ := exists_powerLog O P zℓ hzℓ N
  have hZℓH := hframeH hZℓ fun r hr =>
    OriginChart.HasLog.eq_zero_of_mem_subvariety hYH hZℓ hr
  have hxℓ := logMatrix_eq O hN zℓ Zℓ hcℓ bH MH hZℓH bB
  have hxp := logMatrix_eq O hN zp Zp hcp bH MH hZpH bB
  have hrk : (Matrix.of fun j i => zℓ i (bB j)).rank ≤ r := by
    rw [hxℓ]
    refine (rank_sum_smul_le _ hindep _).trans ?_
    rw [← hxp]
    exact (rank_restrict_le zp bB).trans hrank
  -- (L) at `ℓ` on `V° = W ∩ ({Y} × U)`.
  set Qt := prodPoint ((B.power s).map (Algebra.ofId k (PadicAlgCl ℓ)) Y) Q with hQtdef
  have hQt : image Qt ∈ W ∩ sliceSet Y U := by
    refine ⟨?_, (mem_sliceSet Y Q U).mpr hQU⟩
    rw [hQtdef, ← slice_image]
    exact hQW
  have hunif : UniformCyclicDim ((B.power s).prod B) (W ∩ sliceSet Y U) (d + r + e + 1) := by
    intro b hb
    have h1 := hW b hb
    rw [Subvariety.prodWhole_dim, sliceSet_dim, he] at h1
    apply le_of_add_le_add_natCast (e := e)
    refine le_trans ?_ h1
    have hB : ((r + 2 * e + 1 : ℕ) : WithBot ℕ∞) ≤ B.dim := natCast_succ_le_of_lt hδ
    have hsum : d + r + e + 1 + e = d + (r + 2 * e + 1) := by ring
    rw [hsum, Nat.cast_add]
    exact add_le_add hdH hB
  obtain ⟨D, g, hg⟩ := exists_chart Q
  have hpt : (C'.prod D).point
      (Algebra.TensorProduct.productMap ((Algebra.ofId k (PadicAlgCl ℓ)).comp f₀) g) = Qt := by
    rw [Chart.prod_point, ← Chart.map_point, hf₀, hg]
  have key := hL k ((B.power s).prod B) (W ∩ sliceSet Y U) (d + r + e + 1)
    (hWo.isLocallyClosed.inter (sliceSet_closed Y hU).isLocallyClosed) hunif ℓ hℓ Qt hQt
    (C'.prod D) _ hpt ((O.power s).prod O) _ (OriginChart.HasLog.prod hZℓ hw)
  replace key := key.trans (trdeg_mono (OriginChart.HasLog.jointField_prod hZℓ hw
    ((Algebra.ofId k (PadicAlgCl ℓ)).comp f₀) g).le)
  -- The upper bound: `Q` contributes at most `e`, the frame `d`, the span its rank.
  set v : Fin dB → PadicAlgCl ℓ := fun j => w (bB j) with hvdef
  have hv : v ∈ Submodule.span (PadicAlgCl ℓ)
      (Set.range (Matrix.of fun j i => zℓ i (bB j)).col) := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hwspan
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, funext fun j => ?_⟩
    simp only [hvdef, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.of_apply]
  have hwB := hframeB hw fun r hr => OriginChart.HasLog.eq_zero_of_mem_vanishing hw
    (Set.mem_univ _) (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hr
  have hle : jointField ((Algebra.ofId k (PadicAlgCl ℓ)).comp f₀) Zℓ ⊔ jointField g w ≤
      IntermediateField.adjoin k (Set.range g ∪ Set.range (fun t => Zℓ (bH t)) ∪
        entries (Matrix.of fun j i => zℓ i (bB j)) ∪ Set.range v) := by
    refine sup_le (jointField_le.mpr ⟨fun r => IntermediateField.algebraMap_mem _ (f₀ r),
      fun x => ?_⟩) (jointField_le.mpr ⟨fun r => IntermediateField.subset_adjoin _ _
        (Or.inl (Or.inl (Or.inl ⟨r, rfl⟩))), fun x => ?_⟩)
    · rw [hZℓH x]
      exact sum_mem fun t _ => mul_mem (IntermediateField.subset_adjoin _ _
        (Or.inl (Or.inl (Or.inr ⟨t, rfl⟩)))) (IntermediateField.algebraMap_mem _ _)
    · rw [hwB x]
      exact sum_mem fun j _ => mul_mem (IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, rfl⟩))
        (IntermediateField.algebraMap_mem _ _)
  have hub := trdeg_le_of_mem_span_of_le (Set.range g) (Matrix.of fun j i => zℓ i (bB j))
    (fun t => Zℓ (bH t)) (by rw [hxℓ]; exact entries_subset_adjoin _ _) v hv _ hle
  have hQ := trdeg_coords_le D g hU (by rw [hg]; exact hQU) he.le
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range g)) + d +
      (Matrix.of fun j i => zℓ i (bB j)).rank ≤ ((e + d + r : ℕ) : Cardinal) := by
    push_cast
    exact add_le_add (add_le_add hQ le_rfl) (by exact_mod_cast hrk)
  have h3 := (key.trans hub).trans h2
  norm_cast at h3
  omega

end SectionConjecture.PartI
