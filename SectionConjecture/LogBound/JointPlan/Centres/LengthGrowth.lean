import SectionConjecture.LogBound.JointPlan.Centres.Pair

/-!
# Uniform growth of the uncharged centre lengths

Lemma 17.1 (`trrank.tex` 242–268) and the length convention (14.6) in `trperiod.tex`
1160–1190. Fix the presentation before taking the good lifts. Bounds on the flag levels
then give a linear bound in the band endpoint for the six uncharged readings.
-/

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.NumberTheory.Transcendence Groups PeriodBounds FlagInterpolation
open OAI.AlgebraicGeometry.ZilberPink Grid
open Filter Centres

namespace Centres

open HodgeData

private theorem fits_kernel {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : FI}
    {a : MarkedWires.Central S K h d} (e : Presentation a L R)
    {F : Tape ℂ (ListIndex S)} {P : ℕ} (hF : Fits P F) : Fits P (e.kernel F) := by
  refine ⟨fun _ _ hp => Submodule.comap_mono (hF.anti hp), ?_, ?_⟩
  · simp [Presentation.kernel, hF.lo]
  · simp only [Presentation.kernel, hF.hi]
    apply LinearMap.ker_eq_bot.mpr
    intro z z' hz
    change e.vector z 0 0 0 0 0 0 0 = e.vector z' 0 0 0 0 0 0 0 at hz
    have he := e.independent (funext fun j => congrFun hz (.inl (.inl j)))
    exact funext fun j => congrFun he (.inl j)

private theorem abs_height_le {I : Type} [Fintype I] [DecidableEq I]
    {F : Tape ℂ I} {P : ℕ} (hF : Fits P F) : |(ht F : ℝ)| ≤ Fintype.card I * P := by
  obtain ⟨d, _, hs⟩ := exists_shows hF.finite
  rw [hs.ht, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [← Finset.sum_const, ← nsmul_eq_mul, ← Finset.card_univ]
  apply Finset.sum_le_sum
  intro i _
  have hd := (hs.fits_iff.mp hF) i
  exact abs_le.mpr ⟨by exact_mod_cast hd.1, by exact_mod_cast hd.2⟩

private theorem abs_sum_le_card_mul {I : Type} [Fintype I] (v : I → ℝ) (M : ℝ)
    (hv : ∀ i, |v i| ≤ M) : |∑ i, v i| ≤ (Fintype.card I : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans (by
    simpa only [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_card_nsmul Finset.univ (fun i => |v i|) M (fun i _ => hv i))

private theorem abs_sub_le_add_abs (r a : ℝ) : |r - a| ≤ |r| + |a| := by
  simpa [abs_sub_comm (0 : ℝ) a] using abs_sub_le r 0 a

private theorem abs_gross_le {I : Type} [Fintype I] [DecidableEq I]
    (m : I → ℝ) {F G : Tape ℂ I} {P : ℕ} (hF : Fits P F) (hG : Fits P G)
    (r η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    |RankTests.gross m F G r η| ≤
      2 * (Fintype.card I : ℝ) * (|r| + (∑ i, |m i|) + P) := by
  have hm := abs_sum_le_card_mul (fun i => r - m i) (|r| + ∑ i, |m i|) (fun i =>
    (abs_sub_le_add_abs r (m i)).trans (add_le_add le_rfl
      (Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_univ i))))
  have h₀ : 0 ≤ η := hη.1
  have h₁ : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have hht : |η * (ht F : ℝ) + (1 - η) * (ht G : ℝ)| ≤ (Fintype.card I : ℝ) * P := by
    calc
      _ ≤ η * |(ht F : ℝ)| + (1 - η) * |(ht G : ℝ)| := by
        simpa only [abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁] using
          abs_add_le (η * (ht F : ℝ)) ((1 - η) * (ht G : ℝ))
      _ ≤ η * ((Fintype.card I : ℝ) * P) + (1 - η) * ((Fintype.card I : ℝ) * P) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_height_le hF) h₀)
          (mul_le_mul_of_nonneg_left (abs_height_le hG) h₁)
      _ = _ := by ring
  unfold RankTests.gross
  calc
    _ ≤ 2 * |∑ i, (r - m i)| + 2 * |η * (ht F : ℝ) + (1 - η) * (ht G : ℝ)| := by
      simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
        abs_add_le (2 * ∑ i, (r - m i)) (2 * (η * (ht F : ℝ) + (1 - η) * (ht G : ℝ)))
    _ ≤ 2 * ((Fintype.card I : ℝ) * (|r| + ∑ i, |m i|)) + 2 * ((Fintype.card I : ℝ) * P) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (mul_le_mul_of_nonneg_left hht (by norm_num))
    _ = _ := by ring

private theorem length_bound_mono {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) :
    a * (2 * T) ≤ 2 * b * T := by
  calc
    _ ≤ b * (2 * T) := mul_le_mul_of_nonneg_right hab (by positivity)
    _ = _ := by ring

variable {S : MarkedWires.Shape} {h d R : ℕ} {w u : ℕ → ℕ} {B : Scales.Band}
  {f : Frame S h d}

/-- With the flag levels confined to `[-P, P]`, the uncharged lengths in all common displays
of one presentation are bounded by a single affine function of `|r|`. Lemma 17.1 and (14.6). -/
theorem Presentations.exists_pair_lengths_bound (p : Presentations f w R) (P : ℕ) :
    ∃ C : ℝ, ∀ {i : ℕ} {j : f.Γ i} {H : Ranks.Hodge h d R}, PairAt p B u H i j →
      Fits P (f.mainFlags i j).active → Fits P (f.mainFlags i j).dormant →
      ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
        |(f.mainFlags i j).lengths r η s| ≤ C * (1 + |r|) := by
  let m₀ : ℝ := 200 * (R : ℝ) + p.energy
  let M : ℝ := 1 + P + (∑ j, |p.mainMarker j|) + |m₀| + 402 * (R : ℝ)
  let D : ℝ := 1 + Fintype.card p.left.α + Fintype.card (Request h d) *
    Fintype.card (Request h (R - 1)) + Fintype.card S.equations.α +
    Fintype.card S.inputs.α + Fintype.card S.output.α
  refine ⟨2 * M * D, ?_⟩
  intro i j H g hF hG r η hη s
  have hm : 0 ≤ ∑ j, |p.mainMarker j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 1 ≤ M := by
    dsimp only [M]
    linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) R, abs_nonneg m₀]
  have hT : 0 ≤ |r| + M := add_nonneg (abs_nonneg _) (by linarith)
  have hdiag : 0 ≤ (Fintype.card (Request h d) : ℝ) * Fintype.card (Request h (R - 1)) :=
    by positivity
  have hleft := Nat.cast_nonneg (α := ℝ) (Fintype.card p.left.α)
  have heqs := Nat.cast_nonneg (α := ℝ) (Fintype.card S.equations.α)
  have hinputs := Nat.cast_nonneg (α := ℝ) (Fintype.card S.inputs.α)
  have houtput := Nat.cast_nonneg (α := ℝ) (Fintype.card S.output.α)
  have hD : 1 ≤ D := by dsimp only [D]; linarith
  have hD₀ : 0 ≤ D := by linarith
  have hr : |r| + M ≤ M * (1 + |r|) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (abs_nonneg r)]
  have htarget : 2 * D * (|r| + M) ≤ 2 * M * D * (1 + |r|) := by
    calc
      _ ≤ 2 * D * (M * (1 + |r|)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by ring
  apply le_trans _ htarget
  obtain ⟨hηeq, hl⟩ := g.commonFlags.lengths r η
  have hscalar : |scalarLength R r p.energy| ≤ 2 * (|r| + M) := by
    change |2 * (r - m₀) + 2 * (R : ℝ)| ≤ _
    calc
      _ ≤ 2 * |r - m₀| + 2 * (R : ℝ) := by
        simpa only [abs_mul, Nat.abs_cast, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
          abs_add_le (2 * (r - m₀)) (2 * (R : ℝ))
      _ ≤ _ := by
        have := abs_sub_le_add_abs r m₀
        dsimp [M]
        linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) R, abs_nonneg m₀]
  cases s with
  | eta =>
    rw [hηeq, abs_of_nonneg hη.1]
    calc
      η ≤ 1 := hη.2
      _ ≤ 2 * (|r| + M) := by linarith [abs_nonneg r]
      _ ≤ _ := by simpa only [one_mul] using length_bound_mono hD hT
  | scalar =>
    rw [hl.scalar]
    exact hscalar.trans (by simpa only [one_mul] using length_bound_mono hD hT)
  | base =>
    rw [hl.base, hηeq]
    have hraw : |(p.main i).rawLength (f.mainFlags i j) p.mainMarker r η| ≤
        2 * (Fintype.card p.left.α : ℝ) * (|r| + M) := by
      refine (abs_gross_le p.mainMarker (fits_kernel (p.main i) hF)
        (fits_kernel (p.main i) hG) r η hη).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [M]
      linarith [abs_nonneg m₀, Nat.cast_nonneg (α := ℝ) R]
    have hcoeff : |coefficientKernel h d R r p.energy η| ≤
        (Fintype.card (Request h d) : ℝ) * (Fintype.card (Request h (R - 1)) : ℝ) *
          (2 * (|r| + M)) := by
      unfold coefficientKernel
      rw [mul_assoc]
      apply abs_sum_le_card_mul
      intro μ
      apply abs_sum_le_card_mul
      intro ν
      have hd : (ν.degree : ℝ) ≤ (R : ℝ) := by exact_mod_cast ν.degree_le.trans (Nat.sub_le R 1)
      have hn : 0 ≤ (1 - η) * (R : ℝ) := mul_nonneg (sub_nonneg.mpr hη.2) (by positivity)
      have he : (1 - η) * (R : ℝ) ≤ (R : ℝ) := by
        simpa using mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) hη.1)
          (Nat.cast_nonneg (α := ℝ) R)
      change |2 * (r - (m₀ + 200 * ν.degree)) + 2 * ((ν.degree : ℝ) + (1 - η) * R)| ≤ _
      calc
        _ ≤ 2 * |r - (m₀ + 200 * ν.degree)| + 2 * ((ν.degree : ℝ) + (1 - η) * R) := by
          simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
            abs_of_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) ν.degree) hn)] using
            abs_add_le (2 * (r - (m₀ + 200 * ν.degree)))
              (2 * ((ν.degree : ℝ) + (1 - η) * R))
        _ ≤ _ := by
          have hdiff := abs_sub_le_add_abs r (m₀ + 200 * ν.degree)
          have hadd : |m₀ + 200 * (ν.degree : ℝ)| ≤ |m₀| + 200 * (ν.degree : ℝ) := by
            simpa only [abs_of_nonneg (show 0 ≤ 200 * (ν.degree : ℝ) by positivity)] using
              abs_add_le m₀ (200 * (ν.degree : ℝ))
          dsimp [M]
          linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) R]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * (Fintype.card p.left.α : ℝ) * (|r| + M) +
          (Fintype.card (Request h d) : ℝ) * (Fintype.card (Request h (R - 1)) : ℝ) *
            (2 * (|r| + M)) := add_le_add hraw hcoeff
      _ = ((Fintype.card p.left.α : ℝ) + Fintype.card (Request h d) *
            Fintype.card (Request h (R - 1))) * (2 * (|r| + M)) := by ring
      _ ≤ _ := length_bound_mono (by dsimp only [D]; linarith) hT
  | eqs =>
    rw [hl.equations, hl.scalar, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine (mul_le_mul_of_nonneg_left hscalar (by positivity)).trans ?_
    have hcard : (Fintype.card S.equations.α : ℝ) ≤ D := by dsimp only [D]; linarith
    exact length_bound_mono hcard hT
  | inputs =>
    rw [hl.inputs, hl.scalar, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
    refine (mul_le_mul_of_nonneg_left hscalar (by positivity)).trans ?_
    have hcard : (Fintype.card S.inputs.α : ℝ) ≤ D := by dsimp only [D]; linarith
    exact length_bound_mono hcard hT
  | output =>
    rw [hl.output]
    have hout : |g.data.outputLength r| ≤ (Fintype.card S.output.α : ℝ) * (2 * (|r| + M)) := by
      unfold HodgeData.outputLength
      apply abs_sum_le_card_mul
      intro k
      let n := (g.data.outputColumns k).val.degree
      have hn : (n : ℝ) ≤ 2 * (R : ℝ) := by
        have hn := (g.data.outputColumns k).property
        exact_mod_cast (show n ≤ 2 * R by dsimp [n]; omega)
      change |2 * (r - 200 * (n : ℝ)) + 2 * (n : ℝ)| ≤ _
      rw [show 2 * (r - 200 * (n : ℝ)) + 2 * (n : ℝ) = 2 * (r - 199 * (n : ℝ)) by ring,
        abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
      have h := abs_sub_le_add_abs r (199 * (n : ℝ))
      rw [abs_of_nonneg (by positivity : 0 ≤ 199 * (n : ℝ))] at h
      dsimp [M]
      linarith [Nat.cast_nonneg (α := ℝ) P, Nat.cast_nonneg (α := ℝ) R, abs_nonneg m₀]
    refine hout.trans ?_
    have hcard : (Fintype.card S.output.α : ℝ) ≤ D := by dsimp only [D]; linarith
    exact length_bound_mono hcard hT

end Centres

/-- The good lifts of a frame satisfy the length-growth estimate of Lemma 17.1 provided
both common flags have a fixed range and the lifts use one fixed presentation. -/
theorem Frame.lengths_growth_of_pairs {S : MarkedWires.Shape} {h d R : ℕ} {w u : ℕ → ℕ}
    {B : Scales.Band} {f : Frame S h d} {P : ℕ} {l : Filter ℕ} (p : Presentations f w R)
    (hf : ∀ᶠ i in l, ∀ j ∈ f.good i,
      Fits P (f.mainFlags i j).active ∧ Fits P (f.mainFlags i j).dormant)
    (hp : ∀ᶠ i in l, ∀ j ∈ f.good i, ∃ H, Nonempty (PairAt p B u H i j)) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ j ∈ f.good i, ∀ r η, η ∈ Set.Icc (0 : ℝ) 1 → ∀ s,
      |(f.mainFlags i j).lengths r η s| ≤ C * (1 + |r|) := by
  obtain ⟨C, hC⟩ := p.exists_pair_lengths_bound (B := B) (u := u) P
  refine ⟨C, ?_⟩
  filter_upwards [hf, hp] with i hfi hpi
  intro j hj
  obtain ⟨H, ⟨g⟩⟩ := hpi j hj
  exact hC g (hfi j hj).1 (hfi j hj).2

end
end SectionConjecture.LogBound.JointPlan
