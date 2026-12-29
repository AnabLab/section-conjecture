import SectionConjecture.LogBound.AbelianPanel.Blocks

/-!
# Morphisms of mixed Hodge structures at every mark

Recover the two Betti morphisms from the comparison squares. This uses
invertibility of the period matrices and keeps the absolute frame fixed.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix Groups

namespace SectionConjecture.LogBound.AbelianPanel.Framed

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} (F : Framed Y a d)

private lemma hom_at {A : Type} [CommRing A] {X Z : Cell (SchFT A)} {i j : ℤ}
    {s : A →+* ℂ} {x : (Sp A).pt ℂ} (e : Sp.pt s = x)
    (f : ∀ y : (Sp A).pt ℂ, X.HB y ℚ i → Z.HB y ℚ j) (g : X.HN i → Z.HN j)
    (k : Keeps s s (f (Sp.pt s)) g)
    {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {b : Basis n ℚ (X.HB x ℚ i)} {b' : Basis l ℚ (Z.HB x ℚ j)}
    {d : n → X.HN i} {d' : l → Z.HN j} {P : GL n ℂ} {P' : GL l ℂ}
    {β : Matrix l n ℚ} {D : Matrix l n A}
    (h : FitsPeriod x b d P) (h' : FitsPeriod x b' d' P')
    {M : MHS n} {N : MHS l} (hm : FitsMHS x b M) (hn : FitsMHS x b' N)
    (hd : Expresses D (g ∘ d) d')
    (he : P'.val * D.map s = β.map (algebraMap ℚ ℂ) * P.val) :
    M.IsHom N (β.map (algebraMap ℚ ℂ)) := by
  subst x
  suffices ∀ B : Matrix l n ℚ, Expresses B (f (Sp.pt s) ∘ b) b' →
      M.IsHom N (β.map (algebraMap ℚ ℂ)) from this _ (Expresses.basis _ _)
  intro B hB
  have hb := (k.period h h' hB hd).symm.trans he
  have eq : B.map (algebraMap ℚ ℂ) = β.map (algebraMap ℚ ℂ) := by
    simpa [Matrix.mul_assoc] using congrArg (fun U => U * P⁻¹.val) hb
  rw [← eq]
  exact k.mhs hm hn hB

/-- The boundary line is a sub-MHS at every mark. -/
lemma line_hom (v : H.Mark) {M : MHS Unit}
    (hm : FitsMHS (H.seat (H.loc v)) (pointBetti (H.seat (H.loc v))) M) :
    M.IsHom (F.P.fiber v) ((inclusion ℚ ι).map (algebraMap ℚ ℂ)) := by
  have := CohomologyFiberLaws.holds
  have h := CohomologyFiberLaws.delta (H.eval v) (difference (sectionOf G 0) (sectionOf G Y))
    (show (0 : ℤ) + 1 = 1 from rfl)
  exact hom_at (X := single (SFT.base (Sp H.A))) (Z := relative Y) (i := 0) (j := 1)
    (s := H.eval v) (x := H.seat (H.loc v)) rfl
    (fun x => boundaryB (sectionOf G 0) (sectionOf G Y) x)
    (boundary (sectionOf G 0) (sectionOf G Y)) h
    (b := pointBetti (H.seat (H.loc v))) (b' := F.m.b v)
    (P := 1) (P' := F.P.P v) (d' := F.c) (D := inclusion H.A ι) (β := inclusion ℚ ι)
    (d := fun i => (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
      (fieldUnit H i))
    (unit_period_mark H v) (F.frame.period v) hm (F.frame.mhs v)
    (expresses_inclusion F.firstN) (F.first v)

/-- The quotient MHS is absolute cohomology, in the same basis at each mark. -/
lemma quotient_hom (v : H.Mark) {N : MHS ι}
    (hn : FitsMHS (H.seat (H.loc v)) (constantBetti v a) N)
    {Ω : GL ι ℂ} (ho : FitsPeriod (base H) a d Ω) :
    (F.P.fiber v).IsHom N ((projection ℚ ι).map (algebraMap ℚ ℂ)) := by
  have := CohomologyFiberLaws.holds
  have h := CohomologyFiberLaws.map 1 (H.eval v)
    (inCone (difference (sectionOf G 0) (sectionOf G Y)))
  have h₀ : restrictN (sectionOf G 0) (sectionOf G Y) (F.c (.inl ())) = 0 := by
    rw [F.firstN]
    exact ((coneLES (Geo.N H.A) (difference (sectionOf G 0) (sectionOf G Y))).left
      (show (0 : ℤ) + 1 = 1 from rfl)).apply_apply_eq_zero _
  exact hom_at (X := relative Y) (Z := single (overHall G)) (i := 1) (j := 1)
    (s := H.eval v) (x := H.seat (H.loc v)) rfl
    (fun x => restrictB (sectionOf G 0) (sectionOf G Y) x)
    (restrictN (sectionOf G 0) (sectionOf G Y)) h
    (b := F.m.b v) (b' := constantBetti v a) (P := F.P.P v) (P' := Ω)
    (d := F.c) (D := projection H.A ι) (β := projection ℚ ι)
    (d' := fun i => (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d i))
    (F.frame.period v) (absolute_period ho v) (F.frame.mhs v) hn
    (expresses_projection (x := restrictN (sectionOf G 0) (sectionOf G Y) ∘ F.c) h₀ F.restN)
    (F.rows ho v)

end SectionConjecture.LogBound.AbelianPanel.Framed
