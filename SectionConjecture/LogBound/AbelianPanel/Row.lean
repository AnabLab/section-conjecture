import SectionConjecture.LogBound.AbelianPanel.Blocks
import SectionConjecture.LogBound.AbelianPanel.Specified

/-!
# Fixing relative periods by a rational functional at the initial mark

Choose Betti lifts annihilated by the initial functional. At any other mark,
the possible discrepancies from the relative row are rational combinations
of the fixed absolute periods, so continuity forces them to vanish.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Cell Module
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems

namespace SectionConjecture.LogBound.AbelianPanel

/-- Normalize lifts of a quotient basis by subtracting multiples of the boundary. -/
lemma normalized_basis {L M N ι : Type} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module ℚ L] [Module ℚ M] [Module ℚ N] (f : L →ₗ[ℚ] M) (g : M →ₗ[ℚ] N)
    (h : Function.Exact f g) (b : Basis Unit ℚ L) (d : Basis ι ℚ N)
    (x : ι → M) (hx : ∀ i, g (x i) = d i)
    (q : M →ₗ[ℚ] ℚ) (hq : q (f (b ())) = 1) :
    ∃ c : Basis (Unit ⊕ ι) ℚ M, c (.inl ()) = f (b ()) ∧
      (∀ i, g (c (.inr i)) = d i) ∧ ∀ i, q (c (.inr i)) = 0 := by
  have hf : Function.LeftInverse (fun y => q y • b ()) f := by
    intro u
    rw [← b.sum_repr u, Fintype.sum_unique]
    simp [hq]
  let y (i : ι) := x i - q (x i) • f (b ())
  have hy (i : ι) : g (y i) = d i := by
    unfold y
    rw [map_sub, hx, map_smul, h.apply_apply_eq_zero, smul_zero, sub_zero]
  obtain ⟨c, hb, hc⟩ := specified_basis f g hf.injective h b d y hy
  exact ⟨c, hb, fun i => by rw [hc, hy], fun i => by simp [hc, y, hq]⟩

variable {H : Hall} {G : AGp (Sp H.E)} {ι : Type}

/-- A rational Betti basis adapted to the two sections and an initial path functional. -/
theorem corrected_betti (h : G.AbVar) (Y : G.pt (Sp.pt (algebraMap H.E H.A)))
    (a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1))
    (q : (relative Y).HB (H.seat (H.loc H.zero)) ℚ 1 →ₗ[ℚ] ℚ)
    (hq : q (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero))
      (unitB (H.seat (H.loc H.zero)) ℚ 1)) = 1) :
    ∃ b : Basis (Unit ⊕ ι) ℚ ((relative Y).HB (H.seat (H.loc H.zero)) ℚ 1),
      b (.inl ()) = boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero))
        (unitB (H.seat (H.loc H.zero)) ℚ 1) ∧
      (∀ i, restrictB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero)) (b (.inr i)) =
        constantBetti H.zero a i) ∧ ∀ i, q (b (.inr i)) = 0 := by
  obtain ⟨u, _, hu⟩ := abelian_betti h Y H.zero a
  have hex := exact_δS_pullS (SFT.anFunctor (H.seat (H.loc H.zero))) ℚ
    (difference (sectionOf G 0) (sectionOf G Y)) (show (0 : ℤ) + 1 = 1 from rfl)
  simpa only [pointBetti_apply] using normalized_basis _ _ hex
    (pointBetti (H.seat (H.loc H.zero))) (constantBetti H.zero a)
    (fun i => u (.inr i)) hu q (by rw [pointBetti_apply]; exact hq)

namespace Framed

variable {Y : G.pt (Sp.pt (algebraMap H.E H.A))} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {d : Basis ι H.E ((single G.alg).HN 1)}
    (F : Framed Y a d)

/-- Change the initial marking while retaining the calibrated de Rham basis. -/
theorem corrected (h : G.AbVar)
    (q : (relative Y).HB (H.seat (H.loc H.zero)) ℚ 1 →ₗ[ℚ] ℚ)
    (hq : q (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc H.zero))
      (unitB (H.seat (H.loc H.zero)) ℚ 1)) = 1) :
    ∃ F' : Framed Y a d, F'.c = F.c ∧ ∀ i, q (F'.m.b H.zero (.inr i)) = 0 := by
  obtain ⟨b, hb, hb', hq'⟩ := corrected_betti h Y a q hq
  obtain ⟨m, P, hm, hf, hs⟩ :=
    exists_panel 2 (H := H) (X := relative Y) (n := Unit ⊕ ι) (compatible_eCell G h Y) 1 b F.c
  refine ⟨⟨m, F.c, P, hf, hs, by rw [hm, hb], fun i => by rw [hm, hb'], F.firstN, F.restN⟩,
    rfl, ?_⟩
  exact fun i => by change q (m.b H.zero (.inr i)) = 0; rw [hm, hq']

/-- Pointwise rational path evaluations determine the whole relative row once
the initial marking has been normalized. No continuity of paths is needed. -/
theorem relative_row (h : G.AbVar) (L : C(H.Mark, ι → ℂ))
    (hpath : ∀ v : H.Mark, ∃ q : (relative Y).HB (H.seat (H.loc v)) ℚ 1 →ₗ[ℚ] ℚ,
      q (F.m.b v (.inl ())) = 1 ∧
      ∀ j, ∑ i, (F.P.P v).val i (.inr j) * (q (F.m.b v i) : ℂ) = L v j)
    (q₀ : (relative Y).HB (H.seat (H.loc H.zero)) ℚ 1 →ₗ[ℚ] ℚ)
    (hfirst : q₀ (F.m.b H.zero (.inl ())) = 1)
    (hzero : ∀ i, q₀ (F.m.b H.zero (.inr i)) = 0)
    (hact : ∀ j, ∑ i, (F.P.P H.zero).val i (.inr j) * (q₀ (F.m.b H.zero i) : ℂ) =
      L H.zero j) (v : H.Mark) (j : ι) :
    (F.P.P v).val (.inl ()) (.inr j) = L v j := by
  obtain ⟨Ω, ho⟩ := ground_period h a d
  let u (s : H.Mark) := L s j - (F.P.P s).val (.inl ()) (.inr j)
  have hc : Continuous u := ((continuous_apply j).comp L.continuous).sub
    ((Units.continuous_val.comp F.sound.cont).matrix_elem (.inl ()) (.inr j))
  let r (w : ι → ℚ) := ∑ i, Ω.val i j * (w i : ℂ)
  have sub : Set.range u ⊆ Set.range r := by
    rintro _ ⟨s, rfl⟩
    obtain ⟨q, hq, hL⟩ := hpath s
    refine ⟨fun i => q (F.m.b s (.inr i)), ?_⟩
    unfold u r
    have hs := hL j
    simp [Fintype.sum_sum_type, hq] at hs
    rw [← hs, add_sub_cancel_left]
    exact congrArg (fun M : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℂ =>
      ∑ i, M (.inr i) (.inr j) * (q (F.m.b s (.inr i)) : ℂ)) (F.period_matrix ho s).symm
  have ss := (Set.countable_range r).isTotallyDisconnected _ sub (isPreconnected_range hc)
  have hu : u H.zero = 0 := by
    simp [u, ← hact, Fintype.sum_sum_type, hfirst, hzero]
  exact (sub_eq_zero.mp ((ss (Set.mem_range_self v) (Set.mem_range_self H.zero)).trans hu)).symm

end Framed

end SectionConjecture.LogBound.AbelianPanel
