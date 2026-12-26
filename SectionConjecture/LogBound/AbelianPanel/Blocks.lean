import SectionConjecture.LogBound.AbelianPanel.Frame
import SectionConjecture.LogBound.AbelianPanel.Comparison
import SectionConjecture.LogBound.AbelianPanel.Columns

/-!
# Block form of the period matrix in cone coordinates

At the initial mark the boundary inclusion and the absolute projection
have the prescribed rational matrices. At all other marks, continuity and
rationality of the comparison squares force exactly the same matrices.
-/

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module Matrix

namespace SectionConjecture.LogBound.AbelianPanel.Framed

variable {H : Hall} {G : AGp (Sp H.E)}
    {Y : G.pt (Sp.pt (algebraMap H.E H.A))}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)}
    {d : Basis ι H.E ((single G.alg).HN 1)} (F : Framed Y a d)

private lemma square_at {A : Type} [CommRing A] {X Z : Cell (SchFT A)} {i j : ℤ}
    {s : A →+* ℂ} {x : (Sp A).pt ℂ} (e : Sp.pt s = x)
    (f : ∀ y : (Sp A).pt ℂ, X.HB y ℚ i → Z.HB y ℚ j) (g : X.HN i → Z.HN j)
    (k : Keeps s s (f (Sp.pt s)) g)
    {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {b : Basis n ℚ (X.HB x ℚ i)} {b' : Basis l ℚ (Z.HB x ℚ j)}
    {d : n → X.HN i} {d' : l → Z.HN j} {P : GL n ℂ} {P' : GL l ℂ}
    {β : Matrix l n ℚ} {D : Matrix l n A}
    (h : FitsPeriod x b d P) (h' : FitsPeriod x b' d' P')
    (hb : Expresses β (f x ∘ b) b') (hd : Expresses D (g ∘ d) d') :
    P'.val * D.map s = β.map (algebraMap ℚ ℂ) * P.val := by
  subst x
  exact k.period h h' hb hd

private lemma boundary_square (v : H.Mark) (B : Matrix (Unit ⊕ ι) Unit ℚ)
    (hb : Expresses B (boundaryB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v)) ∘
      pointBetti (H.seat (H.loc v))) (F.m.b v)) :
    (F.P.P v).val * (inclusion H.A ι).map (H.eval v) =
      B.map (algebraMap ℚ ℂ) * (1 : GL Unit ℂ).val := by
  have := CohomologyFiberLaws.holds
  have h := CohomologyFiberLaws.delta (H.eval v) (difference (sectionOf G 0) (sectionOf G Y))
    (show (0 : ℤ) + 1 = 1 from rfl)
  exact square_at (X := single (SFT.base (Sp H.A))) (Z := relative Y) (i := 0) (j := 1)
    (s := H.eval v) (x := H.seat (H.loc v)) rfl
    (fun x => boundaryB (sectionOf G 0) (sectionOf G Y) x)
    (boundary (sectionOf G 0) (sectionOf G Y)) h
    (b := pointBetti (H.seat (H.loc v))) (b' := F.m.b v)
    (P := 1) (P' := F.P.P v) (d' := F.c) (D := inclusion H.A ι) (β := B)
    (d := fun i => (Along.singleCart (SFT.Cart.base (Sp.map (algebraMap H.E H.A)))).pullN 0
      (fieldUnit H i))
    (unit_period_mark H v) (F.frame.period v) hb (expresses_inclusion F.firstN)

/-- The comparison on the boundary line is constant across markings. -/
lemma first (v : H.Mark) : (F.P.P v).val * (inclusion H.A ι).map (H.eval v) =
    (inclusion ℚ ι).map (algebraMap ℚ ℂ) * (1 : Matrix Unit Unit ℂ) := by
  let U (s : H.Mark) := (F.P.P s).val * (inclusion H.A ι).map (H.eval s)
  have c : Continuous U := by
    refine (Units.continuous_val.comp F.sound.cont).matrix_mul (continuous_matrix fun i j => ?_)
    exact (Sol.continuous_apply _).comp H.loc.continuous
  refine fixed_square (P := fun _ => (1 : GL Unit ℂ)) c continuous_const
    (fun s => ⟨_, F.boundary_square s _ (Expresses.basis _ _)⟩) H.zero _
    (F.boundary_square H.zero _ (expresses_inclusion ?_)) v
  rw [F.firstB, Function.comp_apply, pointBetti_apply]

variable {Ω : GL ι ℂ}

private lemma restriction_square (ho : FitsPeriod (base H) a d Ω)
    (v : H.Mark) (B : Matrix ι (Unit ⊕ ι) ℚ)
    (hb : Expresses B (restrictB (sectionOf G 0) (sectionOf G Y) (H.seat (H.loc v)) ∘
      F.m.b v) (constantBetti v a)) :
    Ω.val * (projection H.A ι).map (H.eval v) =
      B.map (algebraMap ℚ ℂ) * (F.P.P v).val := by
  have := CohomologyFiberLaws.holds
  have h := CohomologyFiberLaws.map 1 (H.eval v)
    (inCone (difference (sectionOf G 0) (sectionOf G Y)))
  have h₀ : restrictN (sectionOf G 0) (sectionOf G Y) (F.c (.inl ())) = 0 := by
    rw [F.firstN]
    exact ((coneLES (Geo.N H.A) (difference (sectionOf G 0) (sectionOf G Y))).left
      (show (0 : ℤ) + 1 = 1 from rfl)).apply_apply_eq_zero _
  exact square_at (X := relative Y) (Z := single (overHall G)) (i := 1) (j := 1)
    (s := H.eval v) (x := H.seat (H.loc v)) rfl
    (fun x => restrictB (sectionOf G 0) (sectionOf G Y) x)
    (restrictN (sectionOf G 0) (sectionOf G Y)) h
    (b := F.m.b v) (b' := constantBetti v a) (P := F.P.P v) (P' := Ω)
    (d := F.c) (D := projection H.A ι) (β := B)
    (d' := fun i => (Along.singleCart (G.alg.cart (Sp.map (algebraMap H.E H.A)))).pullN 1 (d i))
    (F.frame.period v) (absolute_period ho v) hb
    (expresses_projection (x := restrictN (sectionOf G 0) (sectionOf G Y) ∘ F.c) h₀ F.restN)

/-- The absolute rows of the comparison are the periods of the ground variety. -/
lemma rows (ho : FitsPeriod (base H) a d Ω) (v : H.Mark) :
    Ω.val * (projection H.A ι).map (H.eval v) =
      (projection ℚ ι).map (algebraMap ℚ ℂ) * (F.P.P v).val := by
  let U (s : H.Mark) := Ω.val * (projection H.A ι).map (H.eval s)
  have c : Continuous U := by
    refine continuous_const.matrix_mul (continuous_matrix fun i j => ?_)
    exact (Sol.continuous_apply _).comp H.loc.continuous
  refine fixed_square c F.sound.cont (fun s => ⟨_, F.restriction_square ho s _ (Expresses.basis _ _)⟩)
    H.zero _ (F.restriction_square ho H.zero _ (expresses_projection ?_ F.restB)) v
  rw [Function.comp_apply, F.firstB]
  exact (exact_δS_pullS _ _ _ (show (0 : ℤ) + 1 = 1 from rfl)).apply_apply_eq_zero _

/-- The relative row is the only part that varies with the marking. -/
theorem period_matrix (ho : FitsPeriod (base H) a d Ω) (v : H.Mark) :
    (F.P.P v).val = Matrix.fromBlocks 1
      (Matrix.of fun _ j => (F.P.P v).val (.inl ()) (.inr j)) 0 Ω.val :=
  block_form (F.first v) (F.rows ho v)

/-- A fixed absolute matrix and a continuous family of relative periods. -/
theorem exists_period_matrix (h : G.AbVar) :
    ∃ Ω : GL ι ℂ, FitsPeriod (base H) a d Ω ∧
      ∃ ℓ : C(H.Mark, ι → ℂ), ∀ v, (F.P.P v).val =
        Matrix.fromBlocks 1 (Matrix.of fun _ j => ℓ v j) 0 Ω.val := by
  obtain ⟨Ω, hΩ⟩ := ground_period h a d
  refine ⟨Ω, hΩ, ⟨fun v j => (F.P.P v).val (.inl ()) (.inr j), ?_⟩, F.period_matrix hΩ⟩
  exact continuous_pi fun j => (continuous_apply (.inr j)).comp
    ((continuous_apply (.inl ())).comp (Units.continuous_val.comp F.sound.cont))

end SectionConjecture.LogBound.AbelianPanel.Framed
