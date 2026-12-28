import SectionConjecture.LogBound.AbelianPanel.DivisionPanelMap

/-!
# The division map on a pulled-back panel

For #2720, relativepaths 23–53. It suffices to identify the two
Betti bases on a single fibre of the auxiliary cover. The new de Rham
basis is obtained by base change and need not be identified with the
one used to calculate the division record.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds MarkedSystems GeometricFamilies
open Cell Module

namespace SectionConjecture.LogBound.AbelianPanel

variable {H J : Hall} {κ : Type} [Fintype κ] [DecidableEq κ]
    {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)}
    {m : Marking H κ X 1} {d : Basis κ H.A (X.HN 1)} {P : Panel 2 H κ}

/-- Identify the pullback marking at one mark, then use uniqueness to
equip that marking with the pullback of the original period frame. -/
theorem pull_frame_at (hX : Compatible X) (hY : Compatible Y)
    (frame : m.DefinesPeriodFrame d P) (k : Marking J κ Y 1)
    (φ : Pass J H) (a : Along Y X (Sp.map φ.ψ)) (ha : a.IsCart) (s : J.Mark)
    (eq : ∀ j, a.pullB ℚ 1 (φ.seatOfEq (φ.loc_lift s).symm) (m.b (φ.lift s) j) = k.b s j) :
    ∃ d', k.DefinesPeriodFrame d' (P.pull φ) ∧ ∀ j, a.pullN 1 (d j) = d' j := by
  have := BettiMarkingLaws.holds
  have := MarkedGeneratorLaws.holds
  obtain ⟨l, hl⟩ := BettiMarkingLaws.pull m φ a ha
  have el : l.b s = k.b s := Basis.eq_of_apply_eq fun j => (hl s j).symm.trans (eq j)
  have ek : l = k :=
    (BettiMarkingLaws.marking (BettiMarkingLaws.solid hY) s (k.b s)).unique el rfl
  subst l
  exact MarkedGeneratorLaws.panel_pull hX ha hl frame

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : AGp (Sp J.E)}
    (E : G.VecExt) (N : ℕ) (D : E.total.pt (Sp.pt (algebraMap J.E J.A)))
    {a a' : Basis ι ℚ ((single G.alg).HB (base J) ℚ 1)}
    {b b' : Basis ι J.E ((single G.alg).HN 1)}

set_option maxHeartbeats 400000 in
/-- The division matrix computed on the auxiliary family is also
the matrix from the pullback of the given panel downstairs. -/
theorem Framed.division_panel_pull
    (F : Framed (E.p.pt _ ((N • 𝟙 E.total).pt _ D)) a b) (T : Framed (E.p.pt _ D) a' b')
    (h : G.AbVar) (z : ι → ℤ)
    (cols : ∀ j, pullB (J.seat (J.loc J.zero)) ℚ 1 (divisionMap E N D)
        (F.m.b J.zero (.inr j)) =
      N • T.m.b J.zero (.inr j) - (z j : ℚ) • T.m.b J.zero (.inl ()))
    {M : Marking H (Unit ⊕ ι) X 1} {C : Basis (Unit ⊕ ι) H.A (X.HN 1)}
    {R : Panel 2 H (Unit ⊕ ι)} (hX : Compatible X) (frame : M.DefinesPeriodFrame C R)
    (φ : Pass J H) (v : Along (relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D))) X (Sp.map φ.ψ))
    (hv : v.IsCart) (s : J.Mark)
    (eq : ∀ j, v.pullB ℚ 1 (φ.seatOfEq (φ.loc_lift s).symm) (M.b (φ.lift s) j) = F.m.b s j) :
    ∃ u : (R.pull φ).Map T.P, u.β = divisionMatrix ℚ N z := by
  have := MarkedGeneratorLaws.holds
  have hY := compatible_eCell G h (E.p.pt _ ((N • 𝟙 E.total).pt _ D))
  obtain ⟨c, hf, _⟩ := pull_frame_at hX hY frame F.m φ v hv s eq
  obtain ⟨_, _, _, he⟩ := F.division_panel_map E N D T h z cols
  obtain ⟨u, _, hu⟩ := MarkedGeneratorLaws.panel_map
    (H := J) (i := 1) (X := relative (E.p.pt _ ((N • 𝟙 E.total).pt _ D)))
    (Y := relative (E.p.pt _ D)) (m := F.m) (k := T.m) (d := c) (d' := T.c)
    (R := R.pull φ) (S := T.P) hY (compatible_eCell G h (E.p.pt _ D))
    hf T.frame (divisionMap E N D)
  exact ⟨u, (hu J.zero).unique (he J.zero) (T.m.b J.zero).linearIndependent⟩

end SectionConjecture.LogBound.AbelianPanel
