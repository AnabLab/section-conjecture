import SectionConjecture.LogBound.JointPlan.Centres.ColumnMarkers
import SectionConjecture.LogBound.JointPlan.Centres.GrossRaw
import SectionConjecture.LogBound.JointPlan.Centres.OutputInverses
import SectionConjecture.LogBound.JointPlan.Centres.Profiles
import SectionConjecture.LogBound.JointPlan.Centres.RowRanks

/-!
# The transfer of the ten rows of Lemma 17.1

Lemma 17.1 (`lem:table`, `manuscript/trrank.tex` 268–288, proof 289–362), step 5 of #1944: the
ten tests of `RankChecks` (`Frame.lean`) from the hypotheses `FromCentres` (`Centres.lean`),
`FromCentres.rankChecks`. Each row also uses the inequality between the gross length of its chart
and the raw length of the table, which is step 3. These inequalities are stated as
`GrossBound.PI`, …, `GrossBound.CN`: `gross ≤ raw` on the upper rows `I`, `P_c`, `top`, `CX`, `C`
and `raw ≤ gross` on the lower rows `PI`, `P_c C`, `G`, `CXO`, `CN`, for any central flags, any
kernel projection and any range of the flags. They hold with equality (`gross_start_eq_raw`, …,
`gross_cn_eq_raw` in `GrossRaw.lean`).

At almost every index and in every slot the retained lift of `FromCentres.frames` (`PairAt`)
gives central flags of the display read on the grid. With them the integral chart of each row
(`Charts.lean`) has the standard facts collected in `UpperPack` and `LowerPack`:
* bounded entries (`presentMatrix_bound`) and injectivity;
* the tape before the jets (`rowTape`, `scalarTape` or the pullback of the flag) and its count
  against the charge of the table (`RowRanks.lean`, `Counts.lean`);
* on the upper rows, retractions on both flags (`retracts_last_active` and its siblings) with
  bounds `K · max 1 B ^ N · exp (N' u ^ (α + 10 upper))`, from `Extension.outputSections'` and
  the right inverses of `OutputInverses.lean` (`uniform_equations`, …, `uniform_C`);
* exact cutoffs from the ambient markers to the column markers (step 4, `ColumnMarkers.lean`);
* the inequality of step 3.

`input_of_pack` and `check_of_pack` transfer these facts to the internal grids, where
`Input.of_star` and `Check.lower_of_star` (`Slot.lean`) give the inputs and checks of the row;
`full_of_packs` and its siblings assemble them over a profile. Two facts used there are not fields
of `FromCentres` but follow from it: the grids have a uniform range (`OnProfile.range`), from the
bound on the averaged lengths (`AtCentres.bounded`) and the common scalar length of the energy;
and the lengths of a display grow linearly in their arguments (`CentralFlags.abs_lengths_le`).

The fields `FromCentres.good` and `FromCentres.dims` are not used.
-/

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open RankProfiles RankTests PadCalculus Availability Active Construction
open Module Matrix
open FlagInterpolation (Fits ht pull Tape)

section Hypotheses

variable (S : MarkedWires.Shape) {h d R : ℕ} (H : Ranks.Hodge h d R)

/-- Lemma 17.1, `trrank.tex` 276: the inequality of step 3 of #1944 on the lower row `PI`, the
raw length below the gross length of the chart `startChart` on the tape before the jets. -/
def GrossBound.PI : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ {PZ : Matrix (ListIndex S) (ListIndex S) ℂ},
      (∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t) →
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
        Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
        Construction.raw H .PI (f.lengths r η) ≤
          RankTests.gross (presentMarker m energy f.marker id id Empty.elim)
            (rowTape e E PZ ((presentMatrix e
              (shift σ * select (id : Source L h d R → Source L h d R)) (select id)
              (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.active
              (rowSpace .full true false false false))
            (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
              (select id) (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.dormant) r η

/-- Lemma 17.1, `trrank.tex` 277: the inequality of step 3 of #1944 on the upper row `I`
(`equations`), the gross length of the chart `lastChart` below the raw length. -/
def GrossBound.equations : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ {PZ : Matrix (ListIndex S) (ListIndex S) ℂ},
      (∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t) →
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
        Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
        RankTests.gross (presentMarker m energy f.marker lastLabels id Empty.elim)
          (rowTape e E PZ ((presentMatrix e
            (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
            (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.active
            (rowSpace .zero true false false false))
          (pull ((presentMatrix e
            (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
            (select Empty.elim)).map (Int.cast : ℤ → ℂ)) f.dormant) r η ≤
          Construction.raw H .equations (f.lengths r η)

/-- Lemma 17.1, `trrank.tex` 278: the inequality of step 3 of #1944 on the upper row `P_c`
(`pc`), the gross length of the chart `pcChart` below the raw length. -/
def GrossBound.pc : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ {PZ : Matrix (ListIndex S) (ListIndex S) ℂ},
      (∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t) →
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
        Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
        RankTests.gross (presentMarker m energy f.marker pcLabels Empty.elim Empty.elim)
          (rowTape e E PZ ((presentMatrix e
            (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
            (select (Empty.elim : Empty → S.equations.α))
            (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.active
            (rowSpace .constant false false false false))
          (pull ((presentMatrix e
            (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
            (select (Empty.elim : Empty → S.equations.α))
            (select (Empty.elim : Empty → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.dormant)
            r η ≤
          Construction.raw H .pc (f.lengths r η)

/-- Lemma 17.1, `trrank.tex` 279: the inequality of step 3 of #1944 on the lower row `P_c C`
(`pcC`), the raw length below the gross length of the chart `pcCChart`. -/
def GrossBound.pcC : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ {PZ : Matrix (ListIndex S) (ListIndex S) ℂ},
      (∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t) →
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
        Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
        Construction.raw H .pcC (f.lengths r η) ≤
          RankTests.gross (presentMarker m energy f.marker pcLabels Empty.elim cLabels)
            (rowTape e E PZ ((presentMatrix e
              (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
              (select (Empty.elim : Empty → S.equations.α))
              (select (cLabels (S := S)))).map (Int.cast : ℤ → ℂ)) f.active
              (rowSpace .constant false true false false))
            (pull ((presentMatrix e
              (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
              (select (Empty.elim : Empty → S.equations.α))
              (select (cLabels (S := S)))).map (Int.cast : ℤ → ℂ)) f.dormant) r η

/-- Lemma 17.1, `trrank.tex` 280: the inequality of step 3 of #1944 on the upper row `top`, the
gross length of the chart `topChart` on the pullback of the flag below the raw length. -/
def GrossBound.top : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
      Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
      RankTests.gross (presentMarker m energy f.marker id id id)
        (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
          (select id) (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ)) f.active)
        (pull ((presentMatrix e (shift σ * select (id : Source L h d R → Source L h d R))
          (select id) (select (id : S.shared.α → S.shared.α))).map (Int.cast : ℤ → ℂ))
          f.dormant) r η ≤
        Construction.raw H .top (f.lengths r η)

/-- Lemma 17.1, `trrank.tex` 281: the inequality of step 3 of #1944 on the lower arc row `G`,
the raw length below the gross length of the chart `phChart` on the arc. -/
def GrossBound.G : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A true} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m →
    ∀ {PZ : Matrix (ListIndex S) (ListIndex S) ℂ},
      (∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t) →
      (∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
        (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      (∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) →
      ∀ (σ : Request h d ⊕ Coeff h d R → L.α → ℤ) {na nd : ℕ},
        Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
        Construction.raw H .G (f.lengths r η) ≤
          RankTests.gross (presentMarker m energy f.marker phLabels id
              (fun k => Sum.inr (Sum.inl k) : S.inputs.α → S.shared.α))
            (rowTape e E PZ ((presentMatrix e
              (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
              oppositeMatrix).map (Int.cast : ℤ → ℂ)) f.active arcSpace)
            (pull ((presentMatrix e
              (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
              oppositeMatrix).map (Int.cast : ℤ → ℂ)) f.dormant) r η

/-- Lemma 17.1, `trrank.tex` 282: the inequality of step 3 of #1944 on the upper scalar row
`CX`, the gross length of the chart `cxChart` below the raw length. -/
def GrossBound.CX : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m → ∀ {na nd : ℕ},
    Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
      RankTests.gross ((f.marker ∘ Sum.inr) ∘ cxLabels)
        (scalarTape R ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
        (pull ((select (cxLabels (S := S))).map (Int.cast : ℤ → ℂ))
          (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)) r η ≤
        Construction.raw H .CX (f.lengths r η)

/-- Lemma 17.1, `trrank.tex` 283: the inequality of step 3 of #1944 on the upper scalar row
`C`, the gross length of the chart `cChart` below the raw length. -/
def GrossBound.C : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m → ∀ {na nd : ℕ},
    Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
      RankTests.gross ((f.marker ∘ Sum.inr) ∘ cLabels)
        (scalarTape R ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
        (pull ((select (cLabels (S := S))).map (Int.cast : ℤ → ℂ))
          (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)) r η ≤
        Construction.raw H .C (f.lengths r η)

/-- Lemma 17.1, `trrank.tex` 284: the inequality of step 3 of #1944 on the lower scalar row
`CXO`, the raw length below the gross length of the chart `cxoChart` on the pullback of the
scalar flag. -/
def GrossBound.CXO : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m → ∀ {na nd : ℕ},
    Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
      Construction.raw H .CXO (f.lengths r η) ≤
        RankTests.gross ((f.marker ∘ Sum.inr) ∘ cxoLabels)
          (pull ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ))
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active))
          (pull ((select (cxoLabels (S := S))).map (Int.cast : ℤ → ℂ))
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)) r η

/-- Lemma 17.1, `trrank.tex` 285: the inequality of step 3 of #1944 on the lower arc row `CN`,
the raw length below the gross length of the chart `cnChart` on the arc. -/
def GrossBound.CN : Prop :=
  ∀ {K : Region} {L : Groups.FI} {c : MarkedWires.Central S K h d} {A : HodgeData S H}
    {b : Location A true} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R), CentralFlags e E f energy m → ∀ {na nd : ℕ},
    Fits na f.active → Fits nd f.dormant → ∀ r η : ℝ,
      Construction.raw H .CN (f.lengths r η) ≤
        RankTests.gross ((f.marker ∘ Sum.inr) ∘ cnLabels)
          (scalarTape R ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ)) f.active)
          (pull ((select (cnLabels (S := S))).map (Int.cast : ℤ → ℂ))
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)) r η

end Hypotheses

section Standard

/-- Exact marker cutoffs bound the column markers by a bound on the row markers. -/
theorem abs_le_of_cutoff_iff {I J : Type} [Fintype J] {A : Matrix I J ℤ} {μ : I → ℝ}
    {w : J → ℝ} (h : ∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff w r)
    {B : ℝ} (hμ : ∀ a, |μ a| ≤ B) (b : J) : |w b| ≤ B := by
  classical
  have hb (r : ℝ) : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ r ↔ w b ≤ r :=
    (h r _).trans (single_mem_cutoff w r b)
  refine abs_le.mpr ⟨not_lt.mp fun hlt => ?_, not_lt.mp fun hlt => ?_⟩
  · have h0 := (hb (w b)).mpr le_rfl
    have h1 : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ (w b - 1) := fun a _ =>
      h0 a (hlt.trans_le (abs_le.mp (hμ a)).1)
    linarith [(hb (w b - 1)).mp h1]
  · have h1 : A.map (Int.cast : ℤ → ℂ) *ᵥ Pi.single b 1 ∈ cutoff μ B := fun a ha =>
      absurd ha (not_lt.mpr (abs_le.mp (hμ a)).2)
    linarith [(hb B).mp h1]

/-- The uncharged length of a row is affine in the six slots, with integer coefficients. -/
theorem raw_affine {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) :
    ∃ c₀ c₁ c₂ c₃ c₄ c₅ c₆ : ℤ, ∀ x : Data, raw H a x = c₀ + c₁ * x .eta + c₂ * x .scalar +
      c₃ * x .base + c₄ * x .eqs + c₅ * x .inputs + c₆ * x .output := by
  set s : ℤ := ∑ ν, (H.p ν : ℤ)
  have hs : (s : ℝ) = ∑ ν, (H.p ν : ℝ) := by push_cast [s]; rfl
  set n : ℤ := (Request.count h d : ℤ)
  set w : ℤ := (Request.weight h d : ℤ)
  set o : ℤ := (H.omitted : ℤ)
  cases a
  · refine ⟨-w + 2 * s, -2 * s, n, 1, 1, 0, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs, Ranks.Costs.full]
    push_cast [n, w, hs]
    ring
  · refine ⟨0, 0, 0, 1, 1, 0, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨0, 0, 1, 1, 0, 0, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨0, 0, 2, 1, 0, 0, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨-w + 2 * s, -2 * s, n + 1, 1, 1, 2, 1, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs, Ranks.Costs.full]
    push_cast [n, w, hs]
    ring
  · refine ⟨-w + 2 * s - 2 * o, -2 * s + 2 * o, n - 1, 1, 1, 1, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs, Ranks.Costs.hyperplane, Ranks.Costs.full]
    push_cast [n, w, hs, o]
    ring
  · refine ⟨0, 0, 1, 0, 0, 1, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨0, 0, 1, 0, 0, 0, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨0, 0, 1, 0, 0, 1, 1, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring
  · refine ⟨0, 0, 1, 0, 0, 1, 0, fun x => ?_⟩
    simp only [raw, model, Ranks.Hodge.costs]
    push_cast
    ring

end Standard

section Internal

/-- A standard range of the transfer of a flag, with its antitonicity, is a standard range of the
internal flag. -/
theorem star_fits_of_asFlt (n : ℕ) : ∀ᵂ M, ∀ (I : Type) [FrameIx I] [Finite I] (F : iFlt ℂ I),
    Fits n (asFlt ℂ I F) → ☆(Antitone F) → ☆(Fits n F) := by
  eventually M =>
  intro I _ _ F h ha
  have h' := (‡(asFlt_fits ℂ) I F n).1 ⟨h, ha⟩
  rw [‡(star_natCast_nat n)] at h'
  transfer [h']
  exact h'

/-- The standard part of the gross length of internal tapes with standard ranges and bounded
markers, at real arguments: the gross length of the transferred tapes and of the standard parts
of the markers. -/
theorem st_gross_star (n Mk : ℕ) : ∀ᵂ M, ∀ (J : Type) [FrameIx J] [Fintype J]
    (B D : iFlt ℂ J) (wm : iVec ℝ J) (r η : ℝ),
    ☆(Fits n B) → ☆(Fits n D) → ☆(∀ b, |wm b| ≤ Mk) →
    Limited (☆(RankTests.gross wm B D ⬡(realEmbed r) ⬡(realEmbed η)) : ★ ℝ) ∧
    st (☆(RankTests.gross wm B D ⬡(realEmbed r) ⬡(realEmbed η)) : ★ ℝ) =
      RankTests.gross (fun b => st (asVec ℝ J wm b)) (asFlt ℂ J B) (asFlt ℂ J D) r η := by
  eventually M =>
  intro J _ _ B D wm r η hB hD hw
  have hsplit : (☆(RankTests.gross wm B D ⬡(realEmbed r) ⬡(realEmbed η)) : ★ ℝ) =
      2 * ☆(∑ j, (⬡(realEmbed r) - wm j)) + 2 * (realEmbed η * ☆((ht B : ℝ)) +
        (1 - realEmbed η) * ☆((ht D : ℝ))) := by
    unfold RankTests.gross
    transfer
    rfl
  obtain ⟨v, hv⟩ : ∃ v : iVec ℝ J, v = ✧(fun j => ⬡(realEmbed r) - wm j) := ⟨_, rfl⟩
  have h1 : ∀ b, asVec ℝ J v b = realEmbed r - asVec ℝ J wm b := by
    intro b
    rw [asVec_apply, asVec_apply, hv]
    transfer
    rfl
  have hsum : (☆(∑ j, (⬡(realEmbed r) - wm j)) : ★ ℝ) =
      ∑ b, (realEmbed r - asVec ℝ J wm b) := by
    rw [← Finset.sum_congr rfl fun b _ => h1 b, ‡(asVec_sum ℝ) J v, hv]
    transfer
    rfl
  have hB' := ‡(ht_asFlt n) J B hB
  have hD' := ‡(ht_asFlt n) J D hD
  have htB : (☆((ht B : ℝ)) : ★ ℝ) = ((ht (asFlt ℂ J B) : ℤ) : ★ ℝ) := by
    rw [show ((ht (asFlt ℂ J B) : ℤ) : ★ ℝ) = (((ht (asFlt ℂ J B) : ℤ) : ★ ℤ) : ★ ℝ) by
      rw [coeZR, map_intCast], hB']
    transfer
    rfl
  have htD : (☆((ht D : ℝ)) : ★ ℝ) = ((ht (asFlt ℂ J D) : ℤ) : ★ ℝ) := by
    rw [show ((ht (asFlt ℂ J D) : ℤ) : ★ ℝ) = (((ht (asFlt ℂ J D) : ℤ) : ★ ℤ) : ★ ℝ) by
      rw [coeZR, map_intCast], hD']
    transfer
    rfl
  have hl : ∀ b, Limited (asVec ℝ J wm b) := by
    intro b
    refine (Limited.natCast Mk).of_abs_le ?_
    rw [asVec_apply, ‡(Stage.cast_nat Mk)]
    transfer [hw]
    exact hw _
  have hr := Limited.map_real realEmbed r
  have hη := Limited.map_real realEmbed η
  rw [hsplit, hsum, htB, htD]
  have hs : Limited (∑ b, (realEmbed r - asVec ℝ J wm b)) :=
    Limited.sum fun b _ => hr.sub (hl b)
  have hA : Limited ((ht (asFlt ℂ J B) : ℤ) : ★ ℝ) := Limited.intCast _
  have hDl : Limited ((ht (asFlt ℂ J D) : ℤ) : ★ ℝ) := Limited.intCast _
  have h2 : Limited (2 : ★ ℝ) := Limited.ofNat 2
  have hq := (hη.mul hA).add ((Limited.one.sub hη).mul hDl)
  refine ⟨(h2.mul hs).add (h2.mul hq), ?_⟩
  rw [(h2.mul hs).st_add (h2.mul hq), h2.st_mul hs, h2.st_mul hq,
    (hη.mul hA).st_add ((Limited.one.sub hη).mul hDl), hη.st_mul hA,
    (Limited.one.sub hη).st_mul hDl, Limited.one.st_sub hη,
    Limited.st_sum fun b _ => hr.sub (hl b),
    Finset.sum_congr rfl fun b _ => hr.st_sub (hl b)]
  simp only [st_ofNat, st_one, st_map_real, st_intCast]
  rfl

/-- The standard part of the uncharged length of a row at internal lengths with limited slots is
the uncharged length at the standard parts. -/
theorem st_raw_star {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) : ∀ᵂ M, ∀ X : ★ Data,
    (∀ s, Limited (☆(X s) : ★ ℝ)) →
    Limited (☆(raw H a X) : ★ ℝ) ∧
      st (☆(raw H a X) : ★ ℝ) = raw H a (fun s => st (☆(X s) : ★ ℝ)) := by
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₆, hc⟩ := raw_affine H a
  eventually M =>
  intro X hX
  have e : (☆(raw H a X) : ★ ℝ) = ☆(c₀ : ℝ) + ☆(c₁ : ℝ) * ☆(X .eta) + ☆(c₂ : ℝ) * ☆(X .scalar) +
      ☆(c₃ : ℝ) * ☆(X .base) + ☆(c₄ : ℝ) * ☆(X .eqs) + ☆(c₅ : ℝ) * ☆(X .inputs) +
      ☆(c₆ : ℝ) * ☆(X .output) := by
    transfer
    exact hc X
  rw [e, ← ‡(Stage.cast_int c₀), ← ‡(Stage.cast_int c₁), ← ‡(Stage.cast_int c₂),
    ← ‡(Stage.cast_int c₃), ← ‡(Stage.cast_int c₄), ← ‡(Stage.cast_int c₅),
    ← ‡(Stage.cast_int c₆), hc]
  have l := fun c : ℤ => Limited.intCast (M := M) c
  have m : ∀ (c : ℤ) (s : Slot), Limited ((c : ★ ℝ) * ☆(X s)) := fun c s => (l c).mul (hX s)
  have sm : ∀ (c : ℤ) (s : Slot), st ((c : ★ ℝ) * ☆(X s)) = c * st (☆(X s) : ★ ℝ) :=
    fun c s => by rw [(l c).st_mul (hX s), st_intCast]
  have a1 := (l c₀).add (m c₁ .eta)
  have a2 := a1.add (m c₂ .scalar)
  have a3 := a2.add (m c₃ .base)
  have a4 := a3.add (m c₄ .eqs)
  have a5 := a4.add (m c₅ .inputs)
  refine ⟨a5.add (m c₆ .output), ?_⟩
  rw [a5.st_add (m c₆ .output), a4.st_add (m c₅ .inputs), a3.st_add (m c₄ .eqs),
    a2.st_add (m c₃ .base), a1.st_add (m c₂ .scalar), (l c₀).st_add (m c₁ .eta), st_intCast,
    sm, sm, sm, sm, sm, sm]

end Internal

section Growth

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : Groups.FI}
  {c : MarkedWires.Central S K h d}

/-- A tape fitting the range `N` has height at most `(N + 1)` times the dimension. -/
theorem abs_ht_le_of_fits {F : Type} [Field F] {I : Type} [Fintype I] {N : ℕ} {T : Tape F I}
    (hT : Fits N T) : |ht T| ≤ ((N : ℤ) + 1) * Fintype.card I := by
  have hc := hT.ht_cuts
  have hd : Module.finrank F (I → F) = Fintype.card I := Module.finrank_fintype_fun_eq_card F
  have hle : ∀ p ∈ Finset.Ico (-(N : ℤ)) (N + 1),
      (Module.finrank F (T (p + 1)) : ℤ) ≤ Fintype.card I := fun p _ => by
    exact_mod_cast (Submodule.finrank_le (T (p + 1))).trans hd.le
  have hs0 : 0 ≤ ∑ p ∈ Finset.Ico (-(N : ℤ)) (N + 1), (Module.finrank F (T (p + 1)) : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hs1 : ∑ p ∈ Finset.Ico (-(N : ℤ)) (N + 1), (Module.finrank F (T (p + 1)) : ℤ) ≤
      (2 * N + 1) * Fintype.card I := by
    refine (Finset.sum_le_sum hle).trans_eq ?_
    rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hc, hd, abs_le]
  have hI : (0 : ℤ) ≤ Fintype.card I := Int.natCast_nonneg _
  constructor <;> nlinarith

/-- The scalar length grows linearly in the right end. -/
theorem abs_scalarLength_le (R : ℕ) (r energy : ℝ) :
    |HodgeData.scalarLength R r energy| ≤ (2 + 402 * R + 2 * |energy|) * (1 + |r|) := by
  unfold HodgeData.scalarLength
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h1 : (0 : ℝ) ≤ (402 * R + 2 * |energy|) * |r| := by positivity
  rw [abs_le]
  constructor <;> nlinarith [neg_abs_le r, le_abs_self r, neg_abs_le energy, le_abs_self energy]

/-- The output length grows linearly in the right end. -/
theorem abs_outputLength_le {H : Ranks.Hodge h d R} (A : HodgeData S H) (r : ℝ) :
    |A.outputLength r| ≤ Fintype.card S.output.α * (2 + 796 * R) * (1 + |r|) := by
  unfold HodgeData.outputLength
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hr : (0 : ℝ) ≤ 796 * R * |r| := by positivity
  calc ∑ j : S.output.α, |2 * (r - 200 * ((A.outputColumns j).val.degree : ℝ)) +
        2 * ((A.outputColumns j).val.degree : ℝ)|
      ≤ ∑ _j : S.output.α, (2 + 796 * (R : ℝ)) * (1 + |r|) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hdeg : ((A.outputColumns j).val.degree : ℝ) ≤ 2 * R := by
          have := (A.outputColumns j).property
          exact_mod_cast (show (A.outputColumns j).val.degree ≤ 2 * R by omega)
        have hdeg0 : (0 : ℝ) ≤ (A.outputColumns j).val.degree := Nat.cast_nonneg _
        rw [abs_le]
        constructor <;> nlinarith [neg_abs_le r, le_abs_self r]
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The coefficient kernel grows linearly in the right end and in the active length. -/
theorem abs_coefficientKernel_le (r energy η : ℝ) :
    |HodgeData.coefficientKernel h d R r energy η| ≤
      (∑ _μ : Request h d, ∑ ν : Request h (R - 1),
        (2 + 404 * (R : ℝ) + 2 * |energy| + 402 * ν.degree)) * ((1 + |r|) * (1 + |η|)) := by
  unfold HodgeData.coefficientKernel
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  have hν : (0 : ℝ) ≤ ν.degree := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hr0 := abs_nonneg r
  have hη0 := abs_nonneg η
  have hrη : 1 + |r| + |η| ≤ (1 + |r|) * (1 + |η|) := by nlinarith
  have hc0 : (0 : ℝ) ≤ 2 + 404 * (R : ℝ) + 2 * |energy| + 402 * ν.degree := by positivity
  have h1 : |2 * (r - (200 * R + energy + 200 * ν.degree)) +
      2 * ((ν.degree : ℝ) + (1 - η) * R)| ≤
      (2 + 404 * (R : ℝ) + 2 * |energy| + 402 * ν.degree) * (1 + |r| + |η|) := by
    have e1 : (0 : ℝ) ≤ (402 * R + 2 * |energy| + 402 * ν.degree) * |r| := by positivity
    have e2 : (0 : ℝ) ≤ (2 + 2 * |energy| + 402 * ν.degree) * |η| := by positivity
    have e3 : (0 : ℝ) ≤ R * |η| := by positivity
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le r, le_abs_self r, neg_abs_le energy,
      le_abs_self energy, neg_abs_le η, le_abs_self η]
  exact h1.trans (mul_le_mul_of_nonneg_left hrη hc0)

/-- The raw kernel length grows linearly in the right end and in the active length, with a slope
linear in the range of the flags. -/
theorem abs_rawLength_le (e : Presentation c L R) {f : Display S} (m : L.α → ℝ) {n : ℕ}
    (ha : Fits n f.active) (hd : Fits n f.dormant) (r η : ℝ) :
    |e.rawLength f m r η| ≤ (6 * Fintype.card L.α + 2 * ∑ a, |m a|) *
      (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|))) := by
  unfold Presentation.rawLength RankTests.gross
  have hr0 := abs_nonneg r
  have hη0 := abs_nonneg η
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnL : (0 : ℝ) ≤ Fintype.card L.α := Nat.cast_nonneg _
  have hm0 : 0 ≤ ∑ a, |m a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set H₀ : ℝ := ((n : ℝ) + 1) * Fintype.card L.α with hH₀
  have hH0 : 0 ≤ H₀ := by positivity
  have h1' : |(ht (e.kernel f.active) : ℝ)| ≤ H₀ := by
    have := abs_ht_le_of_fits (e.kernel_fits ha)
    rw [← Int.cast_abs, hH₀]
    exact_mod_cast this
  have h2' : |(ht (e.kernel f.dormant) : ℝ)| ≤ H₀ := by
    have := abs_ht_le_of_fits (e.kernel_fits hd)
    rw [← Int.cast_abs, hH₀]
    exact_mod_cast this
  have hsum : |∑ a, (r - m a)| ≤ Fintype.card L.α * |r| + ∑ a, |m a| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a, |r - m a| ≤ ∑ a, (|r| + |m a|) :=
          Finset.sum_le_sum fun a _ => abs_sub _ _
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h3 : |1 - η| ≤ 1 + |η| := (abs_sub _ _).trans (by rw [abs_one])
  have hht : |η * ht (e.kernel f.active) + (1 - η) * ht (e.kernel f.dormant)| ≤
      2 * H₀ * (1 + |η|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have i1 : |η| * |(ht (e.kernel f.active) : ℝ)| ≤ |η| * H₀ :=
      mul_le_mul_of_nonneg_left h1' hη0
    have i2 : |1 - η| * |(ht (e.kernel f.dormant) : ℝ)| ≤ (1 + |η|) * H₀ :=
      mul_le_mul h3 h2' (abs_nonneg _) (by positivity)
    have i3 : (0 : ℝ) ≤ H₀ * |η| := by positivity
    linarith
  have hab : 1 + |r| ≤ ((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)) := by
    have : 1 + |r| ≤ (1 + |r|) * (1 + |η|) := le_mul_of_one_le_right (by positivity) (by linarith)
    exact this.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have hnb : H₀ * (1 + |η|) ≤ Fintype.card L.α * (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|))) := by
    rw [hH₀]
    have : (1 + |η|) ≤ (1 + |r|) * (1 + |η|) := le_mul_of_one_le_left (by positivity) (by linarith)
    calc ((n : ℝ) + 1) * Fintype.card L.α * (1 + |η|) =
        Fintype.card L.α * (((n : ℝ) + 1) * (1 + |η|)) := by ring
      _ ≤ _ := by gcongr
  have hra : Fintype.card L.α * |r| + ∑ a, |m a| ≤
      (Fintype.card L.α + ∑ a, |m a|) * (1 + |r|) := by
    have : (0 : ℝ) ≤ (∑ a, |m a|) * |r| := by positivity
    nlinarith
  calc |2 * ∑ a, (r - m a) + 2 * (η * ht (e.kernel f.active) +
          (1 - η) * ht (e.kernel f.dormant))|
      ≤ 2 * (Fintype.card L.α * |r| + ∑ a, |m a|) + 2 * (2 * H₀ * (1 + |η|)) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_two]
        gcongr
    _ ≤ 2 * ((Fintype.card L.α + ∑ a, |m a|) * (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)))) +
          4 * (Fintype.card L.α * (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)))) := by
        have := mul_le_mul_of_nonneg_left hab (by positivity :
          (0 : ℝ) ≤ Fintype.card L.α + ∑ a, |m a|)
        nlinarith
    _ = _ := by ring

/-- The constant of the linear growth of the uncharged lengths (`CentralFlags.abs_lengths_le`). It
depends only on the shape, the Hodge numbers, the kernel and its markers, and the energy. -/
def lengthConst (S : MarkedWires.Shape) (h d R : ℕ) (L : Groups.FI) (energy : ℝ)
    (m : L.α → ℝ) : ℝ :=
  (2 + 402 * R + 2 * |energy|) * (1 + Fintype.card S.equations.α + Fintype.card S.inputs.α) +
    Fintype.card S.output.α * (2 + 796 * R) + (6 * Fintype.card L.α + 2 * ∑ a, |m a|) +
    ∑ _μ : Request h d, ∑ ν : Request h (R - 1), (2 + 404 * R + 2 * |energy| + 402 * ν.degree)

/-- Lemma 17.1, `trrank.tex` 268: the uncharged lengths of the central flags grow at most linearly
in the right end and in the active length, with a slope linear in the range of the flags. -/
theorem CentralFlags.abs_lengths_le {H : Ranks.Hodge h d R} {A : HodgeData S H} {arc : Bool}
    {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    {e : Presentation c L R} (g : CentralFlags e E f energy m) {n : ℕ}
    (ha : Fits n f.active) (hd : Fits n f.dormant) (r η : ℝ) (s : RankProfiles.Slot) :
    |f.lengths r η s| ≤
      lengthConst S h d R L energy m * (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|))) := by
  obtain ⟨hη, hl⟩ := g.lengths r η
  have hr0 := abs_nonneg r
  have hη0 := abs_nonneg η
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hrη : (1 : ℝ) ≤ (1 + |r|) * (1 + |η|) := by nlinarith
  have hab : 1 + |r| ≤ (1 + |r|) * (1 + |η|) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have hQ : (1 + |r|) * (1 + |η|) ≤ ((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  set Q := ((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)) with hQdef
  have hQ0 : 0 ≤ Q := by positivity
  have hm0 : 0 ≤ ∑ a, |m a| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hdeg0 : 0 ≤ ∑ _μ : Request h d, ∑ ν : Request h (R - 1),
      (2 + 404 * (R : ℝ) + 2 * |energy| + 402 * ν.degree) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hcE : (0 : ℝ) ≤ Fintype.card S.equations.α := Nat.cast_nonneg _
  have hcI : (0 : ℝ) ≤ Fintype.card S.inputs.α := Nat.cast_nonneg _
  have hsc0 : (0 : ℝ) ≤ 2 + 402 * R + 2 * |energy| := by positivity
  have hout0 : (0 : ℝ) ≤ Fintype.card S.output.α * (2 + 796 * R) := by positivity
  have hL0 : (0 : ℝ) ≤ 6 * Fintype.card L.α + 2 * ∑ a, |m a| := by positivity
  have hs : |f.lengths r η .scalar| ≤ (2 + 402 * R + 2 * |energy|) * Q := by
    rw [hl.scalar]
    exact (abs_scalarLength_le R r energy).trans
      (mul_le_mul_of_nonneg_left (hab.trans hQ) hsc0)
  have hcard (k : ℕ) (hk : (k : ℝ) ≤ 1 + Fintype.card S.equations.α + Fintype.card S.inputs.α) :
      |(k : ℝ) * f.lengths r η .scalar| ≤
        (2 + 402 * R + 2 * |energy|) * (1 + Fintype.card S.equations.α +
          Fintype.card S.inputs.α) * Q := by
    rw [abs_mul, Nat.abs_cast]
    calc (k : ℝ) * |f.lengths r η .scalar| ≤ k * ((2 + 402 * R + 2 * |energy|) * Q) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)
      _ = (2 + 402 * R + 2 * |energy|) * k * Q := by ring
      _ ≤ _ := by gcongr
  have hG : ∀ x : ℝ, 0 ≤ x → (x ≤ (2 + 402 * R + 2 * |energy|) * (1 + Fintype.card S.equations.α +
      Fintype.card S.inputs.α) ∨ x ≤ Fintype.card S.output.α * (2 + 796 * R) ∨
      x ≤ (6 * Fintype.card L.α + 2 * ∑ a, |m a|) + ∑ _μ : Request h d,
        ∑ ν : Request h (R - 1), (2 + 404 * (R : ℝ) + 2 * |energy| + 402 * ν.degree)) →
      x * Q ≤ lengthConst S h d R L energy m * Q := by
    intro x _ hx
    refine mul_le_mul_of_nonneg_right ?_ hQ0
    have h1 : (2 + 402 * (R : ℝ) + 2 * |energy|) ≤ (2 + 402 * R + 2 * |energy|) *
        (1 + Fintype.card S.equations.α + Fintype.card S.inputs.α) :=
      le_mul_of_one_le_right hsc0 (by linarith)
    unfold lengthConst
    rcases hx with hx | hx | hx <;> nlinarith
  cases s
  · rw [hη]
    refine le_trans ?_ (hG 1 zero_le_one (Or.inl (by
      have : (1 : ℝ) ≤ (2 + 402 * R + 2 * |energy|) := by linarith [abs_nonneg energy]
      nlinarith)))
    rw [one_mul]
    nlinarith
  · refine hs.trans (hG _ hsc0 (Or.inl ?_))
    exact le_mul_of_one_le_right hsc0 (by linarith)
  · rw [hl.base, hη]
    refine (abs_add_le _ _).trans ((add_le_add (abs_rawLength_le e m ha hd r η)
      ((abs_coefficientKernel_le r energy η).trans
        (mul_le_mul_of_nonneg_left hQ hdeg0))).trans ?_)
    rw [← add_mul]
    exact hG _ (by positivity) (Or.inr (Or.inr le_rfl))
  · rw [hl.equations]
    exact (hcard _ (by linarith)).trans (hG _ (by positivity) (Or.inl le_rfl))
  · rw [hl.inputs]
    exact (hcard _ (by linarith)).trans (hG _ (by positivity) (Or.inl le_rfl))
  · rw [hl.output]
    refine (abs_outputLength_le A r).trans ?_
    refine (mul_le_mul_of_nonneg_left (hab.trans hQ) hout0).trans ?_
    exact hG _ hout0 (Or.inr (Or.inl le_rfl))

end Growth

section Reads

variable {S : MarkedWires.Shape}

/-- Lemma 17.1, `trrank.tex` 268: the facts on a display used at every grid of its slot. Both
flags are antitone, the uncharged lengths grow linearly with the slope `G` times the range of the
flags (`CentralFlags.abs_lengths_le`), and the scalar length is that of `R` and `energy`. -/
structure Reads (G : ℝ) (R : ℕ) (energy : ℝ) (f : Display S) : Prop where
  antiActive : Antitone f.active
  antiDormant : Antitone f.dormant
  growth : ∀ n : ℕ, Fits n f.active → Fits n f.dormant → ∀ (r η : ℝ) (s : RankProfiles.Slot),
    |f.lengths r η s| ≤ G * (((n : ℝ) + 1) * ((1 + |r|) * (1 + |η|)))
  scalar : ∀ r η : ℝ, f.lengths r η .scalar = HodgeData.scalarLength R r energy

open ScalarCopy.Labels Active.Stage in
/-- Lemma 17.1, `trrank.tex` 268: at a grid whose flags have the range `N`, the uncharged lengths
of a display with linear growth are limited at standard arguments. -/
theorem limited_lengths (G : ℝ) (R : ℕ) (energy : ℝ) (N : ℕ) (a : ℕ → Display S) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      (i : ★ ℕ), test {m | Reads G R energy (a m)} i →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).active)) →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((a i).dormant)) →
      ∀ (r η : ℝ) (s : RankProfiles.Slot),
        Limited (☆((a i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ) := by
  eventually M =>
  intro _ _ _ i h hFa hFd r η s
  unfold test at h
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      F = ✧((a i).active) := ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
      F = ✧((a i).dormant) := ⟨_, rfl⟩
  have hsF := ‡(star_fits_of_asFlt N) _ F (hF ▸ hFa) (by
    transfer [h, hF]
    rw [hF]
    exact h.antiActive)
  have hsF' := ‡(star_fits_of_asFlt N) _ F' (hF' ▸ hFd) (by
    transfer [h, hF']
    rw [hF']
    exact h.antiDormant)
  have hb : |(☆((a i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ)| ≤
      ☆G * (((N : ★ ℝ) + 1) * ((1 + |realEmbed r|) * (1 + |realEmbed η|))) := by
    rw [‡(Stage.cast_nat N)]
    cases s <;>
    · transfer [h, hsF, hsF', hF, hF']
      subst hF hF'
      exact h.growth N hsF hsF' _ _ _
  refine Limited.of_abs_le ?_ hb
  have hr := Limited.map_real realEmbed r
  have hη := Limited.map_real realEmbed η
  exact (‡(limited_fixed G)).mul (((Limited.natCast N).add Limited.one).mul
    ((Limited.one.add hr.abs).mul (Limited.one.add hη.abs)))

end Reads

section Packs

variable {T D : Type} [Fintype T] [Fintype D] [DecidableEq D] {h d R : ℕ}

/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on an upper row at one index, for the
chart `A`, the active and dormant flags `Fa` and `Fd`, the tape `B` before the jets, the row and
column markers `μ` and `wc`, the uncharged lengths `Ln` and the retraction bounds `ba` and `bd`.
The inequality `gross` is the row's inequality of step 3 of #1944. -/
structure UpperPack (H : Ranks.Hodge h d R) (a : Row) (A : Matrix T D ℤ) (Fa Fd : Tape ℂ T)
    (B : Tape ℂ D) (μ : T → ℝ) (wc : D → ℝ) (Ln : ℝ → ℝ → Data) (ba bd : ℝ) (C Mk : ℕ) :
    Prop where
  entries : ∀ i j, |A i j| ≤ C
  injective : Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec
  antiActive : Antitone Fa
  antiDormant : Antitone Fd
  fits : ∀ n : ℕ, R ≤ n → Fits n Fa → Fits n B
  le : ∀ j : Fin R, pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1) ≤ B (j.val + 1)
  off : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = pull (A.map (Int.cast : ℤ → ℂ)) Fa t
  count : ∀ j : Fin R, charge a (H.costs.jets j) +
    finrank ℂ (pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1)) ≤ 0 + finrank ℂ (B (j.val + 1))
  retractActive : ∀ t : ℤ, Retracts (A.map (Int.cast : ℤ → ℂ)) (Fa t) ba
  retractDormant : ∀ t : ℤ, Retracts (A.map (Int.cast : ℤ → ℂ)) (Fd t) bd
  markers : ∀ x, |μ x| ≤ Mk
  cutoff : ∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff wc r
  gross : ∀ r η : ℝ,
    RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd) r η ≤ raw H a (Ln r η)

/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on a lower row at one index, as in
`UpperPack`, with the reverse count and the reverse inequality of step 3, and no retractions. -/
structure LowerPack (H : Ranks.Hodge h d R) (a : Row) (A : Matrix T D ℤ) (Fa Fd : Tape ℂ T)
    (B : Tape ℂ D) (μ : T → ℝ) (wc : D → ℝ) (Ln : ℝ → ℝ → Data) (C Mk : ℕ) : Prop where
  entries : ∀ i j, |A i j| ≤ C
  injective : Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec
  antiActive : Antitone Fa
  antiDormant : Antitone Fd
  fits : ∀ n : ℕ, R ≤ n → Fits n Fa → Fits n B
  le : ∀ j : Fin R, pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1) ≤ B (j.val + 1)
  off : ∀ t : ℤ, t ≤ 0 ∨ (R : ℤ) < t → B t = pull (A.map (Int.cast : ℤ → ℂ)) Fa t
  count : ∀ j : Fin R, relations a (j.val + 1) + finrank ℂ (B (j.val + 1)) ≤
    ambient a (H.costs.jets j) + finrank ℂ (pull (A.map (Int.cast : ℤ → ℂ)) Fa (j.val + 1))
  markers : ∀ x, |μ x| ≤ Mk
  cutoff : ∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff wc r
  gross : ∀ r η : ℝ,
    raw H a (Ln r η) ≤ RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd) r η

end Packs

section Generic

/-- The gross length of a row at a grid position: the standard part of the internal gross
length at the right end and the active length, for a chart with standard injectivity and flags
with standard ranges. -/
theorem st_gross_pull (N Mk : ℕ) : ∀ᵂ M, ∀ (I J : Type) [FrameIx I] [FrameIx J] [Fintype I]
    [Fintype J] (A : iMat ℤ I J) (Fd : iFlt ℂ I) (B : iFlt ℂ J) (wc : iVec ℝ J) (r η : ℝ),
    ☆(Fits N Fd) → ☆(Fits N B) → ☆(Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec) →
    ☆(∀ b, |wc b| ≤ Mk) →
    Limited (☆(RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd) ⬡(realEmbed r)
      ⬡(realEmbed η)) : ★ ℝ) ∧
    st (☆(RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd) ⬡(realEmbed r)
      ⬡(realEmbed η)) : ★ ℝ) =
      RankTests.gross (fun b => st (asVec ℝ J wc b)) (asFlt ℂ J B)
        (pull (complexChart (asMat ℤ I J A)) (asFlt ℂ I Fd)) r η := by
  eventually M =>
  intro I J _ _ _ _ A Fd B wc r η hFd hB hinj hwc
  obtain ⟨Dp, hDp⟩ : ∃ Dp : iFlt ℂ J, Dp = ✧(pull (A.map (Int.cast : ℤ → ℂ)) Fd) := ⟨_, rfl⟩
  have hDpf : ☆(Fits N Dp) := by
    transfer [hFd, hinj, hDp]
    rw [hDp]
    exact hFd.preimage hinj
  have e : (☆(RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd) ⬡(realEmbed r)
      ⬡(realEmbed η)) : ★ ℝ) = ☆(RankTests.gross wc B Dp ⬡(realEmbed r) ⬡(realEmbed η)) := by
    rw [hDp]
    transfer
    rfl
  rw [e, ‡(pull_asFlt) I J A Fd, ← hDp]
  exact ‡(st_gross_star N Mk) J B Dp wc r η hB hDpf hwc

/-- The uncharged length of a row at a grid position: the standard part of the internal length
at internal lengths with limited slots. -/
theorem st_raw_lengths {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) : ∀ᵂ M,
    ∀ (Ln : ★ (ℝ → ℝ → Data)) (r η : ℝ) {x : Data},
    (∀ s, Limited (☆(Ln ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ)) →
    (∀ s, x s = st (☆(Ln ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ)) →
    Limited (☆(raw H a (Ln ⬡(realEmbed r) ⬡(realEmbed η))) : ★ ℝ) ∧
      st (☆(raw H a (Ln ⬡(realEmbed r) ⬡(realEmbed η))) : ★ ℝ) = raw H a x := by
  eventually M =>
  intro Ln r η x hlim hx
  obtain ⟨X, hX⟩ : ∃ X : ★ Data, X = ✧(Ln ⬡(realEmbed r) ⬡(realEmbed η)) := ⟨_, rfl⟩
  have hXs : ∀ s, (☆(X s) : ★ ℝ) = ☆(Ln ⬡(realEmbed r) ⬡(realEmbed η) s) := fun s => by
    rw [hX]
    cases s <;> (transfer; rfl)
  have hR : (☆(raw H a (Ln ⬡(realEmbed r) ⬡(realEmbed η))) : ★ ℝ) = ☆(raw H a X) := by
    rw [hX]
    transfer
    rfl
  have hx' : x = fun s => st (☆(X s) : ★ ℝ) := funext fun s => by rw [hXs, hx]
  rw [hR, hx']
  exact ‡(st_raw_star H a) X fun s => hXs s ▸ hlim s

/-- Lemma 17.1, `trrank.tex` 289–362: one upper row at one grid position from its standard facts
at the index (`UpperPack`), through `Input.of_star`. The flags fit the uniform range `N`, the
lengths are read at the right end of the band and at the active length, and the uncut length
comes from the inequality of step 3 at these two real numbers. -/
theorem input_of_pack {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ)
    (hNR : R ≤ N) :
    ∀ᵂ M, ∀ [BandRules M] (I J : Type) [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : iMat ℤ I J) (Fa Fd : iFlt ℂ I) (B : iFlt ℂ J)
      (μ : iVec ℝ I) (wc : iVec ℝ J) (Ln : ★ (ℝ → ℝ → Data)) (ba bd : ★ ℝ)
      {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : I → ℝ} {Y : Case I},
      ☆(UpperPack H a A Fa Fd B μ wc Ln ba bd C Mk) →
      Huge k → 0 < st β → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Y.F = asFlt ℂ I Fa → Y.G = asFlt ℂ I Fd → (∀ j, |v j| ≤ P) →
      (∀ j, v j = st (asVec ℝ I μ j)) →
      (∀ s, Limited
        (☆(Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)) s) : ★ ℝ)) →
      (∀ s, x s =
        st (☆(Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)) s) : ★ ℝ)) →
      Poly (swell k β) ba → Poly k bd →
      Input (k := k) H a x P β L v Y (asMat ℤ I J A) := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ A Fa Fd B μ wc Ln ba bd k β P L x v Y hp hk hβ hW hY hPN hYF hYG hvP
    hv hlim hx hba hbd
  have hFa : Fits N (asFlt ℂ I Fa) := hYF ▸ hY.active.mono hPN
  have hFd : Fits N (asFlt ℂ I Fd) := hYG ▸ hY.dormant.mono hPN
  have hsa : ☆(Fits N Fa) := ‡(star_fits_of_asFlt N) I Fa hFa (by
    transfer [hp]
    exact hp.antiActive)
  have hsd : ☆(Fits N Fd) := ‡(star_fits_of_asFlt N) I Fd hFd (by
    transfer [hp]
    exact hp.antiDormant)
  have hsB : ☆(Fits N B) := by
    transfer [hp, hsa]
    exact hp.fits N hNR hsa
  have hinj : ☆(Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec) := by
    transfer [hp]
    exact hp.injective
  have hμ : ☆(∀ x, |μ x| ≤ Mk) := by
    transfer [hp]
    exact hp.markers
  have hcut : ☆(∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff wc r) := by
    transfer [hp]
    exact hp.cutoff
  have hwc : ☆(∀ b, |wc b| ≤ Mk) := by
    transfer [hp]
    exact abs_le_of_cutoff_iff hp.cutoff hp.markers
  obtain ⟨hl, hr⟩ := ‡(lowers_reflects_asMat Mk) I J A μ wc hμ hcut
  have hv' : v = fun j => st (asVec ℝ I μ j) := funext hv
  subst hv'
  obtain ⟨hg1, hg2⟩ := ‡(st_gross_pull N Mk) I J A Fd B wc (st (L.right (sLog k))) (x .eta)
    hsd hsB hinj hwc
  obtain ⟨hr1, hr2⟩ := ‡(st_raw_lengths H a) Ln (st (L.right (sLog k))) (x .eta) hlim hx
  have hle : (☆(RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd)
      ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta))) : ★ ℝ) ≤
      ☆(raw H a (Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)))) := by
    transfer [hp]
    exact hp.gross _ _
  refine ‡(Input.of_star H a N N N C) I J A Fa Fd B ba bd hk hβ hW hY hYF hYG hvP hl hr ?_ hba
    hbd (by transfer [hp]; exact hp.entries) hsB hsa hsd (by transfer [hp]; exact hp.le)
    (by transfer [hp]; exact hp.off) (by transfer [hp]; exact hp.count)
    (by transfer [hp]; exact hp.retractActive) (by transfer [hp]; exact hp.retractDormant)
  rw [hYG, ← hg2, ← hr2]
  exact hg1.st_mono hr1 hle

/-- Lemma 17.1, `trrank.tex` 289–362: one lower row at one grid position from its standard facts
at the index (`LowerPack`), through `Check.lower_of_star`. The column markers are bounded by the
range of the grid through lowering and reflection. -/
theorem check_of_pack {h d R : ℕ} (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ)
    (hNR : R ≤ N) :
    ∀ᵂ M, ∀ [BandRules M] (I J : Type) [FrameIx I] [FrameIx J] [Fintype I] [Fintype J]
      [DecidableEq I] [DecidableEq J] (A : iMat ℤ I J) (Fa Fd : iFlt ℂ I) (B : iFlt ℂ J)
      (μ : iVec ℝ I) (wc : iVec ℝ J) (Ln : ★ (ℝ → ℝ → Data))
      {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : I → ℝ} {Y : Case I},
      ☆(LowerPack H a A Fa Fd B μ wc Ln C Mk) →
      Huge k → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Y.F = asFlt ℂ I Fa → Y.G = asFlt ℂ I Fd → (∀ j, |v j| ≤ P) →
      (∀ j, v j = st (asVec ℝ I μ j)) →
      (∀ s, Limited
        (☆(Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)) s) : ★ ℝ)) →
      (∀ s, x s =
        st (☆(Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)) s) : ★ ℝ)) →
      Check (k := k) .lower H a x P β L v Y (asMat ℤ I J A) := by
  eventually M =>
  intro _ I J _ _ _ _ _ _ A Fa Fd B μ wc Ln k β P L x v Y hp hk hW hY hPN hYF hYG hvP
    hv hlim hx
  have hFa : Fits N (asFlt ℂ I Fa) := hYF ▸ hY.active.mono hPN
  have hFd : Fits N (asFlt ℂ I Fd) := hYG ▸ hY.dormant.mono hPN
  have hsa : ☆(Fits N Fa) := ‡(star_fits_of_asFlt N) I Fa hFa (by
    transfer [hp]
    exact hp.antiActive)
  have hsd : ☆(Fits N Fd) := ‡(star_fits_of_asFlt N) I Fd hFd (by
    transfer [hp]
    exact hp.antiDormant)
  have hsB : ☆(Fits N B) := by
    transfer [hp, hsa]
    exact hp.fits N hNR hsa
  have hinj : ☆(Function.Injective (A.map (Int.cast : ℤ → ℂ)).mulVec) := by
    transfer [hp]
    exact hp.injective
  have hμ : ☆(∀ x, |μ x| ≤ Mk) := by
    transfer [hp]
    exact hp.markers
  have hcut : ☆(∀ (r : ℝ) x, A.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ cutoff μ r ↔ x ∈ cutoff wc r) := by
    transfer [hp]
    exact hp.cutoff
  have hwc : ☆(∀ b, |wc b| ≤ Mk) := by
    transfer [hp]
    exact abs_le_of_cutoff_iff hp.cutoff hp.markers
  obtain ⟨hl, hr⟩ := ‡(lowers_reflects_asMat Mk) I J A μ wc hμ hcut
  have hv' : v = fun j => st (asVec ℝ I μ j) := funext hv
  subst hv'
  obtain ⟨hg1, hg2⟩ := ‡(st_gross_pull N Mk) I J A Fd B wc (st (L.right (sLog k))) (x .eta)
    hsd hsB hinj hwc
  obtain ⟨hr1, hr2⟩ := ‡(st_raw_lengths H a) Ln (st (L.right (sLog k))) (x .eta) hlim hx
  have hle : (☆(raw H a (Ln ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta)))) :
      ★ ℝ) ≤ ☆(RankTests.gross wc B (pull (A.map (Int.cast : ℤ → ℂ)) Fd)
        ⬡(realEmbed (st (L.right (sLog k)))) ⬡(realEmbed (x .eta))) := by
    transfer [hp]
    exact hp.gross _ _
  refine ‡(Check.lower_of_star H a N C) I J A Fa Fd B hk hW hY hYF hYG
    (abs_le_of_lowers_reflects hl hr hvP) hl ?_ (by transfer [hp]; exact hp.entries) hinj hsB
    (by transfer [hp]; exact hp.le) (by transfer [hp]; exact hp.off)
    (by transfer [hp]; exact hp.count)
  rw [hYG, ← hg2, ← hr2]
  exact hr1.st_mono hg1 hle

end Generic

section Scalars

open ScalarCopy.Labels Active.Stage

variable {S : MarkedWires.Shape}

/-- The inclusion of the scalar list is the transfer of the standard inclusion. -/
theorem matInr_asMat : ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E]
    [Finite (columns S.shared).E],
    Groups.matInr (columns S.extra).E (columns S.shared).E (★ ℂ) =
      asMat ℂ ((columns S.extra).E ⊕ (columns S.shared).E) (columns S.shared).E
        ✧(Groups.matInr S.extra.α S.shared.α ℂ) := by
  eventually M =>
  intro _ _ _
  rw [Groups.matInr, ‡(asMat_zero ℂ) (columns S.extra).E (columns S.shared).E,
    ‡(asMat_one ℂ) (columns S.shared).E, ‡(asMat_fromRows ℂ) _ _ _ _ _]
  congr 1
  transfer
  rfl

/-- The scalar flag of a transferred display flag is the transfer of its scalar flag. -/
theorem pull_matInr_asFlt (fl : ℕ → Tape ℂ (ListIndex S)) : ∀ᵂ M, ∀ [BandRules M]
    [Finite (columns S.extra).E] [Finite (columns S.shared).E] (i : ★ ℕ),
    pull (Groups.matInr (columns S.extra).E (columns S.shared).E (★ ℂ))
        (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧(fl i)) =
      asFlt ℂ (columns S.shared).E ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (fl i)) := by
  eventually M =>
  intro _ _ _ i
  obtain ⟨A, hA⟩ : ∃ A : iMat ℂ ((columns S.extra).E ⊕ (columns S.shared).E)
      (columns S.shared).E, A = ✧(Groups.matInr S.extra.α S.shared.α ℂ) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E), F = ✧(fl i) :=
    ⟨_, rfl⟩
  rw [‡(matInr_asMat (S := S)), ← hA, ← hF, ‡(asFlt_pull ℂ) _ _ A F]
  congr 1
  rw [hA, hF]
  transfer
  rfl

/-- The markers of the scalar list of a transferred marker vector. -/
theorem asVec_marker_inr (mk : ℕ → ListIndex S → ℝ) : ∀ᵂ M, ∀ [BandRules M] (i : ★ ℕ),
    asVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E) ✧(mk i) ∘ Sum.inr =
      asVec ℝ (columns S.shared).E ✧(mk i ∘ Sum.inr) := by
  eventually M =>
  intro _ i
  obtain ⟨μ, hμ⟩ : ∃ μ : iVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E), μ = ✧(mk i) :=
    ⟨_, rfl⟩
  rw [← hμ, ‡(asVec_inr ℝ) _ _ μ]
  congr 1
  rw [hμ]
  transfer
  rfl

end Scalars

section Range

open ScalarCopy.Labels Active.Stage

variable {S : MarkedWires.Shape}

/-- The table after (14.6), `trperiod.tex` 1160–1210: a bound on the active retractions by a
constant, a power of the active bound and `exp (N u ^ e₀)` is polynomial in the active scale when
`e₀` lies below the generic exponent. -/
theorem poly_activeBound (u : ℕ → ℕ) (ab : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (Na Ne : ℕ) (e₀ : ℝ) :
    ∀ᵂ M, ∀ (i : ★ ℕ) {β : ★ ℝ}, Huge (Active.value u i) → 0 < st β → (☆e₀ : ★ ℝ) ≤ β →
      Poly (swell (Active.value u i) β) (sample ab i) →
      Poly (swell (Active.value u i) β)
        (sample (fun m => K * max 1 (ab m) ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀)) i) := by
  eventually M =>
  intro i β hk hβ he hab
  have hu : Huge (swell (Active.value u i) β) := Huge.of_le hk (le_swell hk hβ)
  have e1 : sample (fun m => K * max 1 (ab m) ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀)) i =
      ☆K * max 1 (sample ab i) ^ Na * sExp ((Ne : ★ ℝ) * Active.value u i ^ (☆e₀ : ★ ℝ)) := by
    rw [← RealAPI.rpow_natCast (max 1 (sample ab i)) Na, ‡(Stage.cast_nat Na),
      ‡(Stage.cast_nat Ne)]
    unfold sample Active.value sExp
    transfer
    simp [Real.rpow_natCast]
  have hK0 : (0 : ★ ℝ) ≤ ☆K := by
    transfer
    exact hK
  have h10 : (0 : ★ ℝ) ≤ max 1 (sample ab i) := le_max_of_le_left zero_le_one
  rw [e1]
  refine Poly.mul (((‡(limited_fixed K)).poly hu).mul (((Poly.one hu).max hab).pow h10 Na hu) hK0
    hu) (poly_swell hk.one_le he le_rfl) (mul_nonneg hK0 (pow_nonneg h10 Na)) hu

/-- The table after (14.6), `trperiod.tex` 1160–1210: a bound on the dormant retractions by a
constant and a power of the dormant bound is polynomial in the scale. -/
theorem poly_dormantBound (u : ℕ → ℕ) (db : ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K) (Nd : ℕ) :
    ∀ᵂ M, ∀ i : ★ ℕ, Huge (Active.value u i) → Poly (Active.value u i) (sample db i) →
      Poly (Active.value u i) (sample (fun m => K * max 1 (db m) ^ Nd) i) := by
  eventually M =>
  intro i hk hdb
  have e1 : sample (fun m => K * max 1 (db m) ^ Nd) i = ☆K * max 1 (sample db i) ^ Nd := by
    rw [← RealAPI.rpow_natCast (max 1 (sample db i)) Nd, ‡(Stage.cast_nat Nd)]
    unfold sample
    transfer
    simp [Real.rpow_natCast]
  have hK0 : (0 : ★ ℝ) ≤ ☆K := by
    transfer
    exact hK
  have h10 : (0 : ★ ℝ) ≤ max 1 (sample db i) := le_max_of_le_left zero_le_one
  rw [e1]
  exact ((‡(limited_fixed K)).poly hk).mul (((Poly.one hk).max hdb).pow h10 Nd hk) hK0 hk

/-- A fixed real number has a standard part of absolute value at most its ceiling. -/
theorem abs_st_fixed_le (x : ℝ) : ∀ᵂ M, |st (☆x : ★ ℝ)| ≤ ⌈|x|⌉₊ := by
  eventually M =>
  have h : |(☆x : ★ ℝ)| ≤ (⌈|x|⌉₊ : ★ ℝ) := by
    rw [‡(Stage.cast_nat ⌈|x|⌉₊)]
    transfer
    exact Nat.le_ceil _
  have hl : Limited (☆x : ★ ℝ) := ‡(limited_fixed x)
  rw [← st_abs]
  simpa using hl.abs.st_mono (Limited.natCast _) h

/-- Lemma 17.1, `trrank.tex` 268: the scalar length read at a grid is that of the right end of the
band, with the standard part of the energy. -/
theorem st_lengths_scalar (G : ℝ) (R : ℕ) (energy : ℝ) (a : ℕ → Display S) :
    ∀ᵂ M, ∀ i : ★ ℕ, test {m | Reads G R energy (a m)} i → ∀ r η : ℝ,
      st (✧((a i).lengths ⬡(realEmbed r) ⬡(realEmbed η) .scalar) : ★ ℝ) =
        2 * (r - (200 * R + st (☆energy : ★ ℝ))) + 2 * R := by
  eventually M =>
  intro i h r η
  unfold test at h
  have e : (✧((a i).lengths ⬡(realEmbed r) ⬡(realEmbed η) .scalar) : ★ ℝ) =
      2 * (realEmbed r - (200 * (R : ★ ℝ) + ☆energy)) + 2 * (R : ★ ℝ) := by
    rw [‡(Stage.cast_nat R)]
    transfer [h]
    rw [h.scalar]
    rfl
  have hE : Limited (☆energy : ★ ℝ) := ‡(limited_fixed energy)
  have hr : Limited (realEmbed r) := Limited.map_real realEmbed r
  have hR : Limited (R : ★ ℝ) := Limited.natCast R
  have h200 : Limited (200 * (R : ★ ℝ)) := (Limited.ofNat 200).mul hR
  have hin : Limited (realEmbed r - (200 * (R : ★ ℝ) + ☆energy)) := hr.sub (h200.add hE)
  rw [e, (((Limited.ofNat 2).mul hin)).st_add ((Limited.ofNat 2).mul hR),
    (Limited.ofNat 2).st_mul hin, (Limited.ofNat 2).st_mul hR, hr.st_sub (h200.add hE),
    h200.st_add hE, (Limited.ofNat 200).st_mul hR]
  simp

end Range

section Slots

open ScalarCopy.Labels Active.Stage

variable {S : MarkedWires.Shape} {h d R : ℕ}

/-- Lemma 17.1, `trrank.tex` 289–362: one upper row of the full register at one grid position,
from its standard facts at all indices of a set holding the index (`UpperPack`, `Reads`). -/
theorem input_full (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ) (hNR : R ≤ N)
    (G energy : ℝ) (D : Groups.FI) (F : ℕ → Matrix (ListIndex S) D.α ℤ) (am : ℕ → Display S)
    (B : ℕ → Tape ℂ D.α) (wc : ℕ → D.α → ℝ) (ba bd : ℕ → ℝ) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      [Finite (columns D).E] (i : ★ ℕ),
      test {m | Reads G R energy (am m)} i →
      test {m | UpperPack H a (F m) (am m).active (am m).dormant (B m) (am m).marker (wc m)
        (am m).lengths (ba m) (bd m) C Mk} i →
      ∀ {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data}
        {v : (columns S.extra).E ⊕ (columns S.shared).E → ℝ}
        {Y : Case ((columns S.extra).E ⊕ (columns S.shared).E)},
      Huge k → 0 < st β → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Y.F = asFlt ℂ _ ✧((am i).active) → Y.G = asFlt ℂ _ ✧((am i).dormant) →
      (∀ j, |v j| ≤ P) → (∀ j, v j = st (asVec ℝ _ ✧((am i).marker) j)) →
      (∀ s, x s = st ✧((am i).lengths ⬡(realEmbed (st (L.right (sLog k))))
        ⬡(realEmbed (x .eta)) s)) →
      Poly (swell k β) (sample ba i) → Poly k (sample bd i) →
      Input (k := k) H a x P β L v Y
        (asMat ℤ ((columns S.extra).E ⊕ (columns S.shared).E) (columns D).E ✧(F i)) := by
  eventually M =>
  intro _ _ _ _ i hr hp k β P L x v Y hk hβ hW hY hPN hYF hYG hvP hv hx hba hbd
  have hFa : Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).active)) :=
    hYF ▸ hY.active.mono hPN
  have hFd : Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).dormant)) :=
    hYG ▸ hY.dormant.mono hPN
  have hlim := ‡(limited_lengths G R energy N am) i hr hFa hFd
  unfold test at hp
  obtain ⟨A', hA⟩ : ∃ A' : iMat ℤ ((columns S.extra).E ⊕ (columns S.shared).E) (columns D).E,
    A' = ✧(F i) := ⟨_, rfl⟩
  obtain ⟨Fa', hFa'⟩ : ∃ Fa' : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
    Fa' = ✧((am i).active) := ⟨_, rfl⟩
  obtain ⟨Fd', hFd'⟩ : ∃ Fd' : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
    Fd' = ✧((am i).dormant) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : iFlt ℂ (columns D).E, B' = ✧(B i) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : iVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E),
    μ' = ✧((am i).marker) := ⟨_, rfl⟩
  obtain ⟨wc', hwc'⟩ : ∃ wc' : iVec ℝ (columns D).E, wc' = ✧(wc i) := ⟨_, rfl⟩
  obtain ⟨Ln', hLn'⟩ : ∃ Ln' : ★ (ℝ → ℝ → Data), Ln' = ✧((am i).lengths) := ⟨_, rfl⟩
  obtain ⟨ba', hba'⟩ : ∃ ba' : ★ ℝ, ba' = ✧(ba i) := ⟨_, rfl⟩
  obtain ⟨bd', hbd'⟩ : ∃ bd' : ★ ℝ, bd' = ✧(bd i) := ⟨_, rfl⟩
  have hLs : ∀ (r η : ℝ) (s : RankProfiles.Slot),
      (☆(Ln' ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ) =
        ✧((am i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) := by
    intro r η s
    rw [hLn']
    cases s <;> (transfer; rfl)
  have h := ‡(input_of_pack H a N C Mk hNR) _ _ A' Fa' Fd' B' μ' wc' Ln' ba' bd' (by
      transfer [hp, hA, hFa', hFd', hB', hμ', hwc', hLn', hba', hbd']
      rw [hA, hFa', hFd', hB', hμ', hwc', hLn', hba', hbd']
      exact hp) hk hβ hW hY
    hPN (hFa' ▸ hYF) (hFd' ▸ hYG) hvP (hμ' ▸ hv) (fun s => by rw [hLs]; exact hlim _ _ s)
    (fun s => by rw [hLs]; exact hx s) (hba' ▸ hba) (hbd' ▸ hbd)
  rw [hA] at h
  exact h

/-- Lemma 17.1, `trrank.tex` 289–362: one lower row of the full register at one grid position,
from its standard facts at all indices of a set holding the index (`LowerPack`, `Reads`). -/
theorem check_full (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ) (hNR : R ≤ N)
    (G energy : ℝ) (D : Groups.FI) (F : ℕ → Matrix (ListIndex S) D.α ℤ) (am : ℕ → Display S)
    (B : ℕ → Tape ℂ D.α) (wc : ℕ → D.α → ℝ) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      [Finite (columns D).E] (i : ★ ℕ),
      test {m | Reads G R energy (am m)} i →
      test {m | LowerPack H a (F m) (am m).active (am m).dormant (B m) (am m).marker (wc m)
        (am m).lengths C Mk} i →
      ∀ {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data}
        {v : (columns S.extra).E ⊕ (columns S.shared).E → ℝ}
        {Y : Case ((columns S.extra).E ⊕ (columns S.shared).E)},
      Huge k → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Y.F = asFlt ℂ _ ✧((am i).active) → Y.G = asFlt ℂ _ ✧((am i).dormant) →
      (∀ j, |v j| ≤ P) → (∀ j, v j = st (asVec ℝ _ ✧((am i).marker) j)) →
      (∀ s, x s = st ✧((am i).lengths ⬡(realEmbed (st (L.right (sLog k))))
        ⬡(realEmbed (x .eta)) s)) →
      Check (k := k) .lower H a x P β L v Y
        (asMat ℤ ((columns S.extra).E ⊕ (columns S.shared).E) (columns D).E ✧(F i)) := by
  eventually M =>
  intro _ _ _ _ i hr hp k β P L x v Y hk hW hY hPN hYF hYG hvP hv hx
  have hFa : Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).active)) :=
    hYF ▸ hY.active.mono hPN
  have hFd : Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).dormant)) :=
    hYG ▸ hY.dormant.mono hPN
  have hlim := ‡(limited_lengths G R energy N am) i hr hFa hFd
  unfold test at hp
  obtain ⟨A', hA⟩ : ∃ A' : iMat ℤ ((columns S.extra).E ⊕ (columns S.shared).E) (columns D).E,
    A' = ✧(F i) := ⟨_, rfl⟩
  obtain ⟨Fa', hFa'⟩ : ∃ Fa' : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
    Fa' = ✧((am i).active) := ⟨_, rfl⟩
  obtain ⟨Fd', hFd'⟩ : ∃ Fd' : iFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E),
    Fd' = ✧((am i).dormant) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : iFlt ℂ (columns D).E, B' = ✧(B i) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : iVec ℝ ((columns S.extra).E ⊕ (columns S.shared).E),
    μ' = ✧((am i).marker) := ⟨_, rfl⟩
  obtain ⟨wc', hwc'⟩ : ∃ wc' : iVec ℝ (columns D).E, wc' = ✧(wc i) := ⟨_, rfl⟩
  obtain ⟨Ln', hLn'⟩ : ∃ Ln' : ★ (ℝ → ℝ → Data), Ln' = ✧((am i).lengths) := ⟨_, rfl⟩
  have hLs : ∀ (r η : ℝ) (s : RankProfiles.Slot),
      (☆(Ln' ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ) =
        ✧((am i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) := by
    intro r η s
    rw [hLn']
    cases s <;> (transfer; rfl)
  have h := ‡(check_of_pack H a N C Mk hNR) _ _ A' Fa' Fd' B' μ' wc' Ln' (β := β) (by
      transfer [hp, hA, hFa', hFd', hB', hμ', hwc', hLn']
      rw [hA, hFa', hFd', hB', hμ', hwc', hLn']
      exact hp) hk hW hY
    hPN (hFa' ▸ hYF) (hFd' ▸ hYG) hvP (hμ' ▸ hv) (fun s => by rw [hLs]; exact hlim _ _ s)
    (fun s => by rw [hLs]; exact hx s)
  rw [hA] at h
  exact h

/-- Lemma 17.1, `trrank.tex` 289–362: one upper row of the scalar list at one grid position, from
its standard facts at all indices of a set holding the index (`UpperPack` on the scalar list,
`Reads`). The lengths are those of the full register, with its flags in the range `N`. -/
theorem input_scalar (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ) (hNR : R ≤ N)
    (G energy : ℝ) (D : Groups.FI) (F : ℕ → Matrix S.shared.α D.α ℤ) (am : ℕ → Display S)
    (B : ℕ → Tape ℂ D.α) (wc : ℕ → D.α → ℝ) (ba bd : ℕ → ℝ) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      [Finite (columns D).E] (i : ★ ℕ),
      test {m | Reads G R energy (am m)} i →
      test {m | UpperPack H a (F m) (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m).active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m).dormant) (B m) ((am m).marker ∘ Sum.inr)
        (wc m) (am m).lengths (ba m) (bd m) C Mk} i →
      ∀ {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : (columns S.shared).E → ℝ}
        {Y : Case (columns S.shared).E},
      Huge k → 0 < st β → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).active)) →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).dormant)) →
      Y.F = asFlt ℂ _ ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).active) →
      Y.G = asFlt ℂ _ ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).dormant) →
      (∀ j, |v j| ≤ P) → (∀ j, v j = st (asVec ℝ _ ✧((am i).marker ∘ Sum.inr) j)) →
      (∀ s, x s = st ✧((am i).lengths ⬡(realEmbed (st (L.right (sLog k))))
        ⬡(realEmbed (x .eta)) s)) →
      Poly (swell k β) (sample ba i) → Poly k (sample bd i) →
      Input (k := k) H a x P β L v Y (asMat ℤ (columns S.shared).E (columns D).E ✧(F i)) := by
  eventually M =>
  intro _ _ _ _ i hr hp k β P L x v Y hk hβ hW hY hPN hFa hFd hYF hYG hvP hv hx hba hbd
  have hlim := ‡(limited_lengths G R energy N am) i hr hFa hFd
  unfold test at hp
  obtain ⟨A', hA⟩ : ∃ A' : iMat ℤ (columns S.shared).E (columns D).E, A' = ✧(F i) := ⟨_, rfl⟩
  obtain ⟨Fa', hFa'⟩ : ∃ Fa' : iFlt ℂ (columns S.shared).E,
    Fa' = ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).active) := ⟨_, rfl⟩
  obtain ⟨Fd', hFd'⟩ : ∃ Fd' : iFlt ℂ (columns S.shared).E,
    Fd' = ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).dormant) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : iFlt ℂ (columns D).E, B' = ✧(B i) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : iVec ℝ (columns S.shared).E, μ' = ✧((am i).marker ∘ Sum.inr) :=
    ⟨_, rfl⟩
  obtain ⟨wc', hwc'⟩ : ∃ wc' : iVec ℝ (columns D).E, wc' = ✧(wc i) := ⟨_, rfl⟩
  obtain ⟨Ln', hLn'⟩ : ∃ Ln' : ★ (ℝ → ℝ → Data), Ln' = ✧((am i).lengths) := ⟨_, rfl⟩
  obtain ⟨ba', hba'⟩ : ∃ ba' : ★ ℝ, ba' = ✧(ba i) := ⟨_, rfl⟩
  obtain ⟨bd', hbd'⟩ : ∃ bd' : ★ ℝ, bd' = ✧(bd i) := ⟨_, rfl⟩
  have hLs : ∀ (r η : ℝ) (s : RankProfiles.Slot),
      (☆(Ln' ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ) =
        ✧((am i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) := by
    intro r η s
    rw [hLn']
    cases s <;> (transfer; rfl)
  have h := ‡(input_of_pack H a N C Mk hNR) _ _ A' Fa' Fd' B' μ' wc' Ln' ba' bd' (by
      transfer [hp, hA, hFa', hFd', hB', hμ', hwc', hLn', hba', hbd']
      rw [hA, hFa', hFd', hB', hμ', hwc', hLn', hba', hbd']
      exact hp) hk hβ hW hY
    hPN (hFa' ▸ hYF) (hFd' ▸ hYG) hvP (hμ' ▸ hv) (fun s => by rw [hLs]; exact hlim _ _ s)
    (fun s => by rw [hLs]; exact hx s) (hba' ▸ hba) (hbd' ▸ hbd)
  rw [hA] at h
  exact h

/-- Lemma 17.1, `trrank.tex` 289–362: one lower row of the scalar list at one grid position, from
its standard facts at all indices of a set holding the index (`LowerPack` on the scalar list,
`Reads`). The lengths are those of the full register, with its flags in the range `N`. -/
theorem check_scalar (H : Ranks.Hodge h d R) (a : Row) (N C Mk : ℕ) (hNR : R ≤ N)
    (G energy : ℝ) (D : Groups.FI) (F : ℕ → Matrix S.shared.α D.α ℤ) (am : ℕ → Display S)
    (B : ℕ → Tape ℂ D.α) (wc : ℕ → D.α → ℝ) :
    ∀ᵂ M, ∀ [BandRules M] [Finite (columns S.extra).E] [Finite (columns S.shared).E]
      [Finite (columns D).E] (i : ★ ℕ),
      test {m | Reads G R energy (am m)} i →
      test {m | LowerPack H a (F m) (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m).active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m).dormant) (B m) ((am m).marker ∘ Sum.inr)
        (wc m) (am m).lengths C Mk} i →
      ∀ {k β : ★ ℝ} {P : ℕ} {L : Band} {x : Data} {v : (columns S.shared).E → ℝ}
        {Y : Case (columns S.shared).E},
      Huge k → Wide k (OrientationData.margin P) L → Y.Costs k P → P ≤ N →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).active)) →
      Fits N (asFlt ℂ ((columns S.extra).E ⊕ (columns S.shared).E) ✧((am i).dormant)) →
      Y.F = asFlt ℂ _ ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).active) →
      Y.G = asFlt ℂ _ ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).dormant) →
      (∀ j, |v j| ≤ P) → (∀ j, v j = st (asVec ℝ _ ✧((am i).marker ∘ Sum.inr) j)) →
      (∀ s, x s = st ✧((am i).lengths ⬡(realEmbed (st (L.right (sLog k))))
        ⬡(realEmbed (x .eta)) s)) →
      Check (k := k) .lower H a x P β L v Y
        (asMat ℤ (columns S.shared).E (columns D).E ✧(F i)) := by
  eventually M =>
  intro _ _ _ _ i hr hp k β P L x v Y hk hW hY hPN hFa hFd hYF hYG hvP hv hx
  have hlim := ‡(limited_lengths G R energy N am) i hr hFa hFd
  unfold test at hp
  obtain ⟨A', hA⟩ : ∃ A' : iMat ℤ (columns S.shared).E (columns D).E, A' = ✧(F i) := ⟨_, rfl⟩
  obtain ⟨Fa', hFa'⟩ : ∃ Fa' : iFlt ℂ (columns S.shared).E,
    Fa' = ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).active) := ⟨_, rfl⟩
  obtain ⟨Fd', hFd'⟩ : ∃ Fd' : iFlt ℂ (columns S.shared).E,
    Fd' = ✧(pull (Groups.matInr S.extra.α S.shared.α ℂ) (am i).dormant) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B' : iFlt ℂ (columns D).E, B' = ✧(B i) := ⟨_, rfl⟩
  obtain ⟨μ', hμ'⟩ : ∃ μ' : iVec ℝ (columns S.shared).E, μ' = ✧((am i).marker ∘ Sum.inr) :=
    ⟨_, rfl⟩
  obtain ⟨wc', hwc'⟩ : ∃ wc' : iVec ℝ (columns D).E, wc' = ✧(wc i) := ⟨_, rfl⟩
  obtain ⟨Ln', hLn'⟩ : ∃ Ln' : ★ (ℝ → ℝ → Data), Ln' = ✧((am i).lengths) := ⟨_, rfl⟩
  have hLs : ∀ (r η : ℝ) (s : RankProfiles.Slot),
      (☆(Ln' ⬡(realEmbed r) ⬡(realEmbed η) s) : ★ ℝ) =
        ✧((am i).lengths ⬡(realEmbed r) ⬡(realEmbed η) s) := by
    intro r η s
    rw [hLn']
    cases s <;> (transfer; rfl)
  have h := ‡(check_of_pack H a N C Mk hNR) _ _ A' Fa' Fd' B' μ' wc' Ln' (β := β) (by
      transfer [hp, hA, hFa', hFd', hB', hμ', hwc', hLn']
      rw [hA, hFa', hFd', hB', hμ', hwc', hLn']
      exact hp) hk hW hY
    hPN (hFa' ▸ hYF) (hFd' ▸ hYG) hvP (hμ' ▸ hv) (fun s => by rw [hLs]; exact hlim _ _ s)
    (fun s => by rw [hLs]; exact hx s)
  rw [hA] at h
  exact h

end Slots

section Assembly

open ScalarCopy ScalarCopy.Labels Active.Stage Realization Flags MeasuredFlags
open Filter Topology

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R c : ℕ} {b : Scales.Band}
  {U : Ultrafilter (Active.Stage u v c)} {r : ℕ → Registers}
  [∀ k, Alphabet (r k).A] [∀ k, Alphabet (r k).B]
  {lab : Labels (fun i => (r (w i)).f) S.extra S.shared}
  {Γ : ℕ → Type} {n : ℕ} {X : Points r w u v c} {y : Active.Stage u v c → Data}
  {z : ∀ i, WeightedSample (Γ i) n} {g : Profile b U y lab (paired r z X)}
  {am : ∀ i, Γ i → Display S}

/-- Lemma 17.1, `trrank.tex` 268: on a profile reading displays whose scalar length is that of the
energy, a bound on the averaged lengths bounds the range of every grid. The scalar lengths of all
grids are that of the common right end, so the average is that length. -/
theorem OnProfile.range (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hon : OnProfile am z g) {G energy : ℝ}
    (hread : ∀ᶠ m in indices hU, ∀ j, Reads G R energy (am m ((z m).index j))) {Bd : ℝ}
    (hy : ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-Bd) Bd) :
    ∀ᶠ q in U.toFilter, ∀ hq : g.keep q,
      let : World := q.world
      let s := g.s q hq
      let _ := s.fi
      let _ := s.fj
      ∀ j : Fin s.n, (s.grids j.val).P ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ := by
  filter_upwards [hon, hy, Filter.eventually_all.2 fun j : Fin n =>
      (hU.eventually (st_lengths_scalar G R energy (fun m => am m ((z m).index j)))).and
        ((Stage.mem hU).mp (hread.mono fun _ h => h j)),
    hU.eventually (abs_st_fixed_le energy)] with q hon hy hsc hE hq
  let : World := q.world
  obtain ⟨hn, hg⟩ := hon hq
  intro s j
  have := s.fi
  have := s.fj
  have og := hg j
  have hroom := og.room.2
  have hlim := (s.grids j.val).valid.2
  set ρ := (lab.band q.i).right (sLog (Active.value u q.i)) with hρ
  have h27 : ((OrientationData.margin (s.grids j.val).P : ℕ) : ℝ) ≤ st ρ := by
    have := (Limited.natCast _).st_mono hlim hroom
    rwa [st_natCast] at this
  have hdat : ∀ j' : Fin s.n, (g.f q hq).data j' .scalar =
      2 * (st ρ - (200 * R + st (☆energy : ★ ℝ))) + 2 * R := by
    intro j'
    rw [(hg j').lengths .scalar]
    exact (hsc (Fin.cast hn j')).1 q.i (hsc _).2 _ _
  have hys : y q .scalar = 2 * (st ρ - (200 * R + st (☆energy : ★ ℝ))) + 2 * R := by
    have havg := congrFun (g.f q hq).avg .scalar
    rw [Finset.sum_apply] at havg
    simp only [Pi.smul_apply, smul_eq_mul, hdat] at havg
    rw [← Finset.sum_mul, s.total, one_mul] at havg
    exact havg.symm
  have hyb := hy .scalar
  rw [hys] at hyb
  have hP : ((s.grids j.val).P : ℝ) ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ := by
    unfold OrientationData.margin at h27
    push_cast at h27
    have hB0 : 0 ≤ Bd := by linarith [hyb.1, hyb.2]
    have hc := Nat.le_ceil Bd
    have hE' := (abs_le.mp hE).2
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hP0 : (0 : ℝ) ≤ (s.grids j.val).P := Nat.cast_nonneg _
    linarith [hyb.2]
  exact_mod_cast hP

/-- Lemma 17.1, `trrank.tex` 289–362: an upper row of the full register on a profile, from its
standard facts at almost every index in every slot (`UpperPack`, `Reads`). The bounds of the
retractions are a constant times powers of the frame bounds, with `exp (N u ^ e₀)` for an exponent
`e₀` below the generic exponents. -/
theorem full_of_packs (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hon : OnProfile am z g) (hy : ∃ Bd : ℝ, ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-Bd) Bd)
    {H : Ranks.Hodge h d R} {a : Row} {Xr : Ranks.Restrictions (fun k => (r k).A)}
    {D : Groups.FI} (ch : RankTests.Chart lab.left D (Register.along w Xr))
    {G energy e₀ K Kd : ℝ} (he₀ : e₀ < 1 - b.δ)
    (hK : 0 ≤ K) (hKd : 0 ≤ Kd) {C Mk Na Ne Nd : ℕ}
    (hread : ∀ᶠ m in indices hU, ∀ j, Reads G R energy (am m ((z m).index j)))
    (hpack : ∀ᶠ m in indices hU, ∀ j, ∃ (Bt : Tape ℂ D.α) (wc : D.α → ℝ),
      UpperPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant Bt
        (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths
        (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
        (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk) :
    JointPlan.Full g a H Xr := by
  obtain ⟨Bd, hBd⟩ := hy
  obtain ⟨p₀, hp1, hp2⟩ := exists_rat_btwn he₀
  have hNR : R ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R := Nat.le_add_left _ _
  let Bf : Fin n → ℕ → Tape ℂ D.α := fun j m => Classical.epsilon fun Bt => ∃ wc : D.α → ℝ,
    UpperPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant Bt
      (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk
  let wf : Fin n → ℕ → D.α → ℝ := fun j m => Classical.epsilon fun wc =>
    UpperPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant (Bf j m)
      (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk
  have hpk : ∀ᶠ m in indices hU, ∀ j, UpperPack H a (ch.F m) (am m ((z m).index j)).active
      (am m ((z m).index j)).dormant (Bf j m) (am m ((z m).index j)).marker (wf j m)
      (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk := by
    filter_upwards [hpack] with m hm j
    exact Classical.epsilon_spec (Classical.epsilon_spec (hm j))
  refine ⟨D, ch, ?_⟩
  filter_upwards [hon, OnProfile.range hU hon hread hBd, hU.eventually (Ix.finite_fixed D),
    Filter.eventually_all.2 fun j : Fin n =>
      (hU.eventually (input_full H a _ C Mk hNR G energy D ch.F (fun m => am m ((z m).index j))
        (Bf j) (wf j)
        (fun m => K * max 1 (am m ((z m).index j)).activeBound ^ Na *
          Real.exp (Ne * (u m : ℝ) ^ e₀))
        (fun m => Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd))).and
      (((Stage.mem hU).mp (hread.mono fun _ h => h j)).and
        ((Stage.mem hU).mp (hpk.mono fun _ h => h j))),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (poly_activeBound u (fun m => (am m ((z m).index j)).activeBound) hK Na Ne e₀),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (poly_dormantBound u (fun m => (am m ((z m).index j)).dormantBound) hKd Nd),
    hU.eventually (star_le_ratCast hp1.le)] with q hon hran fD hin hpa hpd hex hq
  let : World := q.world
  obtain ⟨hn, hg⟩ := hon hq
  have fD' : Finite (columns D).E := fD
  refine ⟨fD', fun j => ?_⟩
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  have og := hg j
  have hret := (g.f q hq).retained j
  obtain ⟨hb0, -, -⟩ := Active.bounds hret
  have hβl : Limited (s.grids j.val).β := limited_of_st_ne_zero hb0.ne'
  have hpβ : (p₀ : ★ ℝ) < (s.grids j.val).β :=
    (Limited.ratCast p₀).lt_of_st_lt hβl (by rw [st_ratCast]; exact hp2.trans hret.1)
  have hP := hran hq j
  exact (hin (Fin.cast hn j)).1 q.i (hin _).2.1 (hin _).2.2 q.scale hb0
    ⟨(s.grids j.val).valid, og.room⟩ (s.grids j.val).costs (by omega) og.active og.dormant
    (Markers.abs_le q.scale (s.grids j.val).markers (s.grids j.val).costs.gauge) og.marker
    og.lengths ((hpa _) q.i q.scale hb0 (hex.trans hpβ.le) og.activeCost)
    ((hpd _) q.i q.scale og.dormantCost)

/-- Lemma 17.1, `trrank.tex` 289–362: a lower row of the full register on a profile, from its
standard facts at almost every index in every slot (`LowerPack`, `Reads`). -/
theorem full_lower_of_packs (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hon : OnProfile am z g) (hy : ∃ Bd : ℝ, ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-Bd) Bd)
    {H : Ranks.Hodge h d R} {a : Row} {Xr : Ranks.Restrictions (fun k => (r k).A)}
    {D : Groups.FI} (ch : RankTests.Chart lab.left D (Register.along w Xr)) {G energy : ℝ}
    {C Mk : ℕ} (hread : ∀ᶠ m in indices hU, ∀ j, Reads G R energy (am m ((z m).index j)))
    (hpack : ∀ᶠ m in indices hU, ∀ j, ∃ (Bt : Tape ℂ D.α) (wc : D.α → ℝ),
      LowerPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant Bt
        (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths C Mk) :
    g.Full .lower a H Xr := by
  obtain ⟨Bd, hBd⟩ := hy
  have hNR : R ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R := Nat.le_add_left _ _
  let Bf : Fin n → ℕ → Tape ℂ D.α := fun j m => Classical.epsilon fun Bt => ∃ wc : D.α → ℝ,
    LowerPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant Bt
      (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths C Mk
  let wf : Fin n → ℕ → D.α → ℝ := fun j m => Classical.epsilon fun wc =>
    LowerPack H a (ch.F m) (am m ((z m).index j)).active (am m ((z m).index j)).dormant (Bf j m)
      (am m ((z m).index j)).marker wc (am m ((z m).index j)).lengths C Mk
  have hpk : ∀ᶠ m in indices hU, ∀ j, LowerPack H a (ch.F m) (am m ((z m).index j)).active
      (am m ((z m).index j)).dormant (Bf j m) (am m ((z m).index j)).marker (wf j m)
      (am m ((z m).index j)).lengths C Mk := by
    filter_upwards [hpack] with m hm j
    exact Classical.epsilon_spec (Classical.epsilon_spec (hm j))
  refine ⟨D, ch, ?_⟩
  filter_upwards [hon, OnProfile.range hU hon hread hBd, hU.eventually (Ix.finite_fixed D),
    Filter.eventually_all.2 fun j : Fin n =>
      (hU.eventually (check_full H a _ C Mk hNR G energy D ch.F (fun m => am m ((z m).index j))
        (Bf j) (wf j))).and
      (((Stage.mem hU).mp (hread.mono fun _ h => h j)).and
        ((Stage.mem hU).mp (hpk.mono fun _ h => h j)))] with q hon hran fD hin hq
  let : World := q.world
  obtain ⟨hn, hg⟩ := hon hq
  have fD' : Finite (columns D).E := fD
  refine ⟨fD', fun j => ?_⟩
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  have og := hg j
  have hP := hran hq j
  exact (hin (Fin.cast hn j)).1 q.i (hin _).2.1 (hin _).2.2 q.scale
    ⟨(s.grids j.val).valid, og.room⟩ (s.grids j.val).costs (by omega) og.active og.dormant
    (Markers.abs_le q.scale (s.grids j.val).markers (s.grids j.val).costs.gauge) og.marker
    og.lengths

/-- Lemma 17.1, `trrank.tex` 289–362: an upper row of the scalar list on a profile, from its
standard facts at almost every index in every slot (`UpperPack` on the scalar list, `Reads`), with
retraction bounds as in `full_of_packs`. -/
theorem scalars_of_packs (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hon : OnProfile am z g) (hy : ∃ Bd : ℝ, ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-Bd) Bd)
    {H : Ranks.Hodge h d R} {a : Row} {Xr : Ranks.Restrictions (fun k => (r k).B)}
    {D : Groups.FI} (ch : RankTests.Chart lab.right D (Register.along w Xr))
    {G energy e₀ K Kd : ℝ} (he₀ : e₀ < 1 - b.δ) (hK : 0 ≤ K) (hKd : 0 ≤ Kd) {C Mk Na Ne Nd : ℕ}
    (hread : ∀ᶠ m in indices hU, ∀ j, Reads G R energy (am m ((z m).index j)))
    (hpack : ∀ᶠ m in indices hU, ∀ j, ∃ (Bt : Tape ℂ D.α) (wc : D.α → ℝ),
      UpperPack H a (ch.F m)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) Bt
        ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths
        (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
        (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk) :
    JointPlan.Scalars g a H Xr := by
  obtain ⟨Bd, hBd⟩ := hy
  obtain ⟨p₀, hp1, hp2⟩ := exists_rat_btwn he₀
  have hNR : R ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R := Nat.le_add_left _ _
  let Bf : Fin n → ℕ → Tape ℂ D.α := fun j m => Classical.epsilon fun Bt => ∃ wc : D.α → ℝ,
    UpperPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) Bt
      ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk
  let wf : Fin n → ℕ → D.α → ℝ := fun j m => Classical.epsilon fun wc =>
    UpperPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) (Bf j m)
      ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk
  have hpk : ∀ᶠ m in indices hU, ∀ j, UpperPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) (Bf j m)
      ((am m ((z m).index j)).marker ∘ Sum.inr) (wf j m) (am m ((z m).index j)).lengths
      (K * max 1 (am m ((z m).index j)).activeBound ^ Na * Real.exp (Ne * (u m : ℝ) ^ e₀))
      (Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd) C Mk := by
    filter_upwards [hpack] with m hm j
    exact Classical.epsilon_spec (Classical.epsilon_spec (hm j))
  refine ⟨D, ch, ?_⟩
  filter_upwards [hon, OnProfile.range hU hon hread hBd, hU.eventually (Ix.finite_fixed D),
    Filter.eventually_all.2 fun j : Fin n =>
      (hU.eventually (input_scalar H a _ C Mk hNR G energy D ch.F
        (fun m => am m ((z m).index j)) (Bf j) (wf j)
        (fun m => K * max 1 (am m ((z m).index j)).activeBound ^ Na *
          Real.exp (Ne * (u m : ℝ) ^ e₀))
        (fun m => Kd * max 1 (am m ((z m).index j)).dormantBound ^ Nd))).and
      (((Stage.mem hU).mp (hread.mono fun _ h => h j)).and
        ((Stage.mem hU).mp (hpk.mono fun _ h => h j))),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (poly_activeBound u (fun m => (am m ((z m).index j)).activeBound) hK Na Ne e₀),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (poly_dormantBound u (fun m => (am m ((z m).index j)).dormantBound) hKd Nd),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (pull_matInr_asFlt (fun m => (am m ((z m).index j)).active)),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (pull_matInr_asFlt (fun m => (am m ((z m).index j)).dormant)),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (asVec_marker_inr (fun m => (am m ((z m).index j)).marker)),
    hU.eventually (star_le_ratCast hp1.le)] with q hon hran fD hin hpa hpd hma hmd hmk hex hq
  let : World := q.world
  obtain ⟨hn, hg⟩ := hon hq
  have fD' : Finite (columns D).E := fD
  refine ⟨fD', fun j => ?_⟩
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  have og := hg j
  have hret := (g.f q hq).retained j
  obtain ⟨hb0, -, -⟩ := Active.bounds hret
  have hβl : Limited (s.grids j.val).β := limited_of_st_ne_zero hb0.ne'
  have hpβ : (p₀ : ★ ℝ) < (s.grids j.val).β :=
    (Limited.ratCast p₀).lt_of_st_lt hβl (by rw [st_ratCast]; exact hp2.trans hret.1)
  have hP := hran hq j
  have hPN : (s.grids j.val).P ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R :=
    hP.trans (Nat.le_add_right _ _)
  obtain ⟨hsh, hmX, hcX, -⟩ := (s.grids j.val).copied
  exact (hin (Fin.cast hn j)).1 q.i (hin _).2.1 (hin _).2.2 q.scale hb0
    ⟨(s.grids j.val).valid, og.room⟩ hcX hPN (og.active ▸ (s.grids j.val).costs.active.mono hPN)
    (og.dormant ▸ (s.grids j.val).costs.dormant.mono hPN)
    (by rw [← hsh.active, og.active]; exact (hma _) q.i)
    (by rw [← hsh.dormant, og.dormant]; exact (hmd _) q.i)
    (Markers.abs_le q.scale hmX hcX.gauge)
    (fun k => by rw [← congrFun ((hmk _) q.i) k]; exact og.marker (Sum.inr k))
    og.lengths ((hpa _) q.i q.scale hb0 (hex.trans hpβ.le) og.activeCost)
    ((hpd _) q.i q.scale og.dormantCost)

/-- Lemma 17.1, `trrank.tex` 289–362: a lower row of the scalar list on a profile, from its
standard facts at almost every index in every slot (`LowerPack` on the scalar list, `Reads`). -/
theorem scalars_lower_of_packs (hU : Tendsto Active.Stage.world U.toFilter World.good)
    (hon : OnProfile am z g) (hy : ∃ Bd : ℝ, ∀ᶠ q in U.toFilter, ∀ s, y q s ∈ Set.Icc (-Bd) Bd)
    {H : Ranks.Hodge h d R} {a : Row} {Xr : Ranks.Restrictions (fun k => (r k).B)}
    {D : Groups.FI} (ch : RankTests.Chart lab.right D (Register.along w Xr)) {G energy : ℝ}
    {C Mk : ℕ} (hread : ∀ᶠ m in indices hU, ∀ j, Reads G R energy (am m ((z m).index j)))
    (hpack : ∀ᶠ m in indices hU, ∀ j, ∃ (Bt : Tape ℂ D.α) (wc : D.α → ℝ),
      LowerPack H a (ch.F m)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) Bt
        ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths C Mk) :
    g.Scalars .lower a H Xr := by
  obtain ⟨Bd, hBd⟩ := hy
  have hNR : R ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R := Nat.le_add_left _ _
  let Bf : Fin n → ℕ → Tape ℂ D.α := fun j m => Classical.epsilon fun Bt => ∃ wc : D.α → ℝ,
    LowerPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) Bt
      ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths C Mk
  let wf : Fin n → ℕ → D.α → ℝ := fun j m => Classical.epsilon fun wc =>
    LowerPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) (Bf j m)
      ((am m ((z m).index j)).marker ∘ Sum.inr) wc (am m ((z m).index j)).lengths C Mk
  have hpk : ∀ᶠ m in indices hU, ∀ j, LowerPack H a (ch.F m)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) (am m ((z m).index j)).dormant) (Bf j m)
      ((am m ((z m).index j)).marker ∘ Sum.inr) (wf j m) (am m ((z m).index j)).lengths C Mk := by
    filter_upwards [hpack] with m hm j
    exact Classical.epsilon_spec (Classical.epsilon_spec (hm j))
  refine ⟨D, ch, ?_⟩
  filter_upwards [hon, OnProfile.range hU hon hread hBd, hU.eventually (Ix.finite_fixed D),
    Filter.eventually_all.2 fun j : Fin n =>
      (hU.eventually (check_scalar H a _ C Mk hNR G energy D ch.F
        (fun m => am m ((z m).index j)) (Bf j) (wf j))).and
      (((Stage.mem hU).mp (hread.mono fun _ h => h j)).and
        ((Stage.mem hU).mp (hpk.mono fun _ h => h j))),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (pull_matInr_asFlt (fun m => (am m ((z m).index j)).active)),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (pull_matInr_asFlt (fun m => (am m ((z m).index j)).dormant)),
    Filter.eventually_all.2 fun j : Fin n => hU.eventually
      (asVec_marker_inr (fun m => (am m ((z m).index j)).marker))]
    with q hon hran fD hin hma hmd hmk hq
  let : World := q.world
  obtain ⟨hn, hg⟩ := hon hq
  have fD' : Finite (columns D).E := fD
  refine ⟨fD', fun j => ?_⟩
  let s := g.s q hq
  let _ := s.fi
  let _ := s.fj
  have og := hg j
  have hP := hran hq j
  have hPN : (s.grids j.val).P ≤ ⌈Bd⌉₊ + 200 * R + ⌈|energy|⌉₊ + R :=
    hP.trans (Nat.le_add_right _ _)
  obtain ⟨hsh, hmX, hcX, -⟩ := (s.grids j.val).copied
  exact (hin (Fin.cast hn j)).1 q.i (hin _).2.1 (hin _).2.2 q.scale
    ⟨(s.grids j.val).valid, og.room⟩ hcX hPN (og.active ▸ (s.grids j.val).costs.active.mono hPN)
    (og.dormant ▸ (s.grids j.val).costs.dormant.mono hPN)
    (by rw [← hsh.active, og.active]; exact (hma _) q.i)
    (by rw [← hsh.dormant, og.dormant]; exact (hmd _) q.i)
    (Markers.abs_le q.scale hmX hcX.gauge)
    (fun k => by rw [← congrFun ((hmk _) q.i) k]; exact og.marker (Sum.inr k))
    og.lengths

end Assembly

section RowPacks

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : Groups.FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

/-- A flag with a simultaneous frame fits some range: its degrees are bounded. -/
theorem Simultaneous.exists_fits {e : Presentation c L R} {F : Tape ℂ (ListIndex S)} {B : ℝ}
    (hS : Simultaneous e arc F B) : ∃ n : ℕ, Fits n F := by
  classical
  obtain ⟨dd, M, hshow, -⟩ := hS
  refine ⟨∑ i, (dd i).natAbs, hshow.fits_iff.2 fun i => ?_⟩
  have : (dd i).natAbs ≤ ∑ i, (dd i).natAbs :=
    Finset.single_le_sum (f := fun i => (dd i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- Both flags of central flags are antitone. -/
theorem CentralFlags.antitone (e : Presentation c L R) (g : CentralFlags e E f energy m) :
    Antitone f.active ∧ Antitone f.dormant :=
  ⟨g.activeFrame.exists_fits.choose_spec.anti, g.dormantFrame.exists_fits.choose_spec.anti⟩

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on an upper row whose tape before the
jets is the uncut tape `rowTape` of a zero-output row space `Sq` (rows `I` and `P_c`). -/
theorem UpperPack.of_rowTape (e : Presentation c L R) (g : CentralFlags e E f energy m)
    {Sq : Submodule ℂ (Param S h d R → ℂ)} (hout : ∀ q ∈ Sq, Param.output q = 0)
    {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
    (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
    (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
      (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
    (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
    {F : Matrix (ListIndex S) D ℤ} (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec)
    (hrange : ∀ y, (∃ x, F.map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q)
    {a : Row} (hch : ∀ j : Fin R,
      charge a (H.costs.jets j) ≤ finrank ℂ ((matchSpace E Sq j).map (b.effectL j)))
    {C Mk : ℕ} (hC : ∀ i j, |F i j| ≤ C) (hMk : ∀ x, |f.marker x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff f.marker r ↔
      x ∈ Centres.cutoff wc r)
    {ba bd : ℝ} (hra : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ)) (f.active t) ba)
    (hrd : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ)) (f.dormant t) bd)
    (hgross : ∀ r η : ℝ, RankTests.gross wc (rowTape e E PZ (F.map (Int.cast : ℤ → ℂ)) f.active Sq)
      (pull (F.map (Int.cast : ℤ → ℂ)) f.dormant) r η ≤ raw H a (f.lengths r η)) :
    UpperPack H a F f.active f.dormant (rowTape e E PZ (F.map (Int.cast : ℤ → ℂ)) f.active Sq)
      f.marker wc f.lengths ba bd C Mk where
  entries := hC
  injective := hG
  antiActive := (g.antitone e).1
  antiDormant := (g.antitone e).2
  fits _ hR hF := rowTape_fits e g (g.antitone e).1 hPF hPfix hPrange hG hrange hF hR
  le j := rowTape_le e PZ _ f.active Sq j
  off _ ht := rowTape_off e PZ _ f.active Sq ht
  count j := by
    have := rowTape_count e g (g.antitone e).1 hout hPF hPfix hPrange hG hrange j (hch j)
    rw [zero_add]
    exact this
  retractActive := hra
  retractDormant := hrd
  markers := hMk
  cutoff := hcut
  gross := hgross

omit [DecidableEq D] in
/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on a lower row whose tape before the
jets is the uncut tape `rowTape` of a zero-output row space `Sq` (rows `PI`, `P_c C`, `G`). -/
theorem LowerPack.of_rowTape (e : Presentation c L R) (g : CentralFlags e E f energy m)
    {Sq : Submodule ℂ (Param S h d R → ℂ)} (hout : ∀ q ∈ Sq, Param.output q = 0)
    {PZ : Matrix (ListIndex S) (ListIndex S) ℂ}
    (hPF : ∀ t, ∀ y ∈ f.active t, PZ *ᵥ y ∈ f.active t)
    (hPfix : ∀ z, PZ *ᵥ ((centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0) =
      (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
    (hPrange : ∀ y, ∃ z, PZ *ᵥ y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z 0)
    {F : Matrix (ListIndex S) D ℤ} (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec)
    (hrange : ∀ y, (∃ x, F.map (Int.cast : ℤ → ℂ) *ᵥ x = y) ↔
      ∃ z, ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec z q)
    {a : Row} (hch : ∀ j : Fin R, finrank ℂ ((matchSpace E Sq j).map (b.effectL j)) +
      relations a (j.val + 1) ≤ ambient a (H.costs.jets j))
    {C Mk : ℕ} (hC : ∀ i j, |F i j| ≤ C) (hMk : ∀ x, |f.marker x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff f.marker r ↔
      x ∈ Centres.cutoff wc r)
    (hgross : ∀ r η : ℝ, raw H a (f.lengths r η) ≤ RankTests.gross wc
      (rowTape e E PZ (F.map (Int.cast : ℤ → ℂ)) f.active Sq)
      (pull (F.map (Int.cast : ℤ → ℂ)) f.dormant) r η) :
    LowerPack H a F f.active f.dormant (rowTape e E PZ (F.map (Int.cast : ℤ → ℂ)) f.active Sq)
      f.marker wc f.lengths C Mk where
  entries := hC
  injective := hG
  antiActive := (g.antitone e).1
  antiDormant := (g.antitone e).2
  fits _ hR hF := rowTape_fits e g (g.antitone e).1 hPF hPfix hPrange hG hrange hF hR
  le j := rowTape_le e PZ _ f.active Sq j
  off _ ht := rowTape_off e PZ _ f.active Sq ht
  count j := by
    rw [add_comm (relations a _)]
    exact rowTape_count_le e g (g.antitone e).1 hout hPF hPfix hPrange hG hrange j (hch j)
  markers := hMk
  cutoff := hcut
  gross := hgross

/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on an upper row of charge zero whose
tape before the jets is the pullback of the flag (row `top`). -/
theorem UpperPack.of_pull {T : Type} [Fintype T] {Fa Fd : Tape ℂ T} (hFa : Antitone Fa)
    (hFd : Antitone Fd) {F : Matrix T D ℤ}
    (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec) {a : Row}
    (hch : ∀ j : Fin R, charge a (H.costs.jets j) = 0) {C Mk : ℕ} (hC : ∀ i j, |F i j| ≤ C)
    {μ : T → ℝ} (hMk : ∀ x, |μ x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff μ r ↔
      x ∈ Centres.cutoff wc r)
    {ba bd : ℝ} (hra : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ)) (Fa t) ba)
    (hrd : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ)) (Fd t) bd) {Ln : ℝ → ℝ → Data}
    (hgross : ∀ r η : ℝ, RankTests.gross wc (pull (F.map (Int.cast : ℤ → ℂ)) Fa)
      (pull (F.map (Int.cast : ℤ → ℂ)) Fd) r η ≤ raw H a (Ln r η)) :
    UpperPack H a F Fa Fd (pull (F.map (Int.cast : ℤ → ℂ)) Fa) μ wc Ln ba bd C Mk where
  entries := hC
  injective := hG
  antiActive := hFa
  antiDormant := hFd
  fits _ _ hF := hF.preimage hG
  le _ := le_rfl
  off _ _ := rfl
  count j := by rw [hch j, zero_add]
  retractActive := hra
  retractDormant := hrd
  markers := hMk
  cutoff := hcut
  gross := hgross

omit [DecidableEq D] in
/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on a lower row without relations
whose tape before the jets is the pullback of the flag (row `CXO`). -/
theorem LowerPack.of_pull {T : Type} [Fintype T] {Fa Fd : Tape ℂ T} (hFa : Antitone Fa)
    (hFd : Antitone Fd) {F : Matrix T D ℤ}
    (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec) {a : Row}
    (hch : ∀ j : Fin R, relations a (j.val + 1) ≤ ambient a (H.costs.jets j)) {C Mk : ℕ}
    (hC : ∀ i j, |F i j| ≤ C) {μ : T → ℝ} (hMk : ∀ x, |μ x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff μ r ↔
      x ∈ Centres.cutoff wc r) {Ln : ℝ → ℝ → Data}
    (hgross : ∀ r η : ℝ, raw H a (Ln r η) ≤ RankTests.gross wc
      (pull (F.map (Int.cast : ℤ → ℂ)) Fa) (pull (F.map (Int.cast : ℤ → ℂ)) Fd) r η) :
    LowerPack H a F Fa Fd (pull (F.map (Int.cast : ℤ → ℂ)) Fa) μ wc Ln C Mk where
  entries := hC
  injective := hG
  antiActive := hFa
  antiDormant := hFd
  fits _ _ hF := hF.preimage hG
  le _ := le_rfl
  off _ _ := rfl
  count j := Nat.add_le_add_right (hch j) _
  markers := hMk
  cutoff := hcut
  gross := hgross

/-- The pullback of an antitone tape is antitone. -/
theorem antitone_pull {T T' : Type} [Fintype T'] {G : Matrix T T' ℂ} {F : Tape ℂ T}
    (hF : Antitone F) : Antitone (pull G F) :=
  fun _ _ h => Submodule.comap_mono (hF h)

/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on an upper row of the scalar list,
whose tape before the jets is `scalarTape` (rows `CX` and `C`). -/
theorem UpperPack.of_scalarTape (e : Presentation c L R) (g : CentralFlags e E f energy m)
    {Sq : Submodule ℂ (Param S h d R → ℂ)}
    (hSq : ∀ q ∈ Sq, Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.output q = 0)
    {F : Matrix S.shared.α D ℤ} (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec)
    (hrange : ∀ y, (∃ x, fromRows 0 (F.map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q)
    {a : Row} (hch : ∀ j : Fin R, charge a (H.costs.jets j) ≤ finrank ℂ (Sq.map (b.effectL j)))
    {C Mk : ℕ} (hC : ∀ i j, |F i j| ≤ C) (hMk : ∀ x, |f.marker x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff (f.marker ∘ Sum.inr) r ↔
      x ∈ Centres.cutoff wc r)
    {ba bd : ℝ} (hra : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ))
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active t) ba)
    (hrd : ∀ t, Retracts (F.map (Int.cast : ℤ → ℂ))
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant t) bd)
    (hgross : ∀ r η : ℝ, RankTests.gross wc (scalarTape R (F.map (Int.cast : ℤ → ℂ)) f.active)
      (pull (F.map (Int.cast : ℤ → ℂ)) (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant))
      r η ≤ raw H a (f.lengths r η)) :
    UpperPack H a F (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)
      (scalarTape R (F.map (Int.cast : ℤ → ℂ)) f.active) (f.marker ∘ Sum.inr) wc f.lengths
      ba bd C Mk where
  entries := hC
  injective := hG
  antiActive := antitone_pull (g.antitone e).1
  antiDormant := antitone_pull (g.antitone e).2
  fits _ hR hF := scalarTape_fits e g hSq hG hrange hF hR
  le j := by
    rw [scalarTape_step]
    exact le_top
  off _ ht := scalarTape_off _ _ ht
  count j := by
    rw [zero_add]
    exact scalarTape_count e g hSq hG hrange j (hch j)
  retractActive := hra
  retractDormant := hrd
  markers x := hMk (.inr x)
  cutoff := hcut
  gross := hgross

omit [DecidableEq D] in
/-- Lemma 17.1, `trrank.tex` 289–362: the standard facts on a lower row of the scalar list,
whose tape before the jets is `scalarTape` (row `CN`). -/
theorem LowerPack.of_scalarTape (e : Presentation c L R) (g : CentralFlags e E f energy m)
    {Sq : Submodule ℂ (Param S h d R → ℂ)}
    (hSq : ∀ q ∈ Sq, Param.P q = 0 ∧ Param.D q = 0 ∧ Param.I q = 0 ∧ Param.output q = 0)
    {F : Matrix S.shared.α D ℤ} (hG : Function.Injective (F.map (Int.cast : ℤ → ℂ)).mulVec)
    (hrange : ∀ y, (∃ x, fromRows 0 (F.map (Int.cast : ℤ → ℂ)) *ᵥ x = y) ↔
      ∃ q ∈ Sq, y = (centralMatrix e).map (Int.cast : ℤ → ℂ) *ᵥ paramVec 0 q)
    {a : Row} (hch : ∀ j : Fin R, finrank ℂ (Sq.map (b.effectL j)) + relations a (j.val + 1) ≤
      ambient a (H.costs.jets j))
    {C Mk : ℕ} (hC : ∀ i j, |F i j| ≤ C) (hMk : ∀ x, |f.marker x| ≤ Mk) {wc : D → ℝ}
    (hcut : ∀ (r : ℝ) x, F.map (Int.cast : ℤ → ℂ) *ᵥ x ∈ Centres.cutoff (f.marker ∘ Sum.inr) r ↔
      x ∈ Centres.cutoff wc r)
    (hgross : ∀ r η : ℝ, raw H a (f.lengths r η) ≤ RankTests.gross wc
      (scalarTape R (F.map (Int.cast : ℤ → ℂ)) f.active)
      (pull (F.map (Int.cast : ℤ → ℂ)) (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant))
      r η) :
    LowerPack H a F (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
      (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant)
      (scalarTape R (F.map (Int.cast : ℤ → ℂ)) f.active) (f.marker ∘ Sum.inr) wc f.lengths
      C Mk where
  entries := hC
  injective := hG
  antiActive := antitone_pull (g.antitone e).1
  antiDormant := antitone_pull (g.antitone e).2
  fits _ hR hF := scalarTape_fits e g hSq hG hrange hF hR
  le j := by
    rw [scalarTape_step]
    exact le_top
  off _ ht := scalarTape_off _ _ ht
  count j := by
    rw [add_comm (relations a _)]
    exact scalarTape_count_le e g hSq hG hrange j (hch j)
  markers x := hMk (.inr x)
  cutoff := hcut
  gross := hgross

end RowPacks

section Uniform

/-- The exponent of the ordinary test lies below the band of `β`: `α + 10 upper < 1 - δ`. -/
theorem _root_.SectionConjecture.LogBound.Scales.Band.exponent_lt (B : Scales.Band) :
    B.α + 10 * B.upper < 1 - B.δ := by
  have h1 := B.gamma.1
  have h2 := B.small
  have h3 := B.positive
  simp only [Scales.Band.α, Scales.Band.upper, Scales.Band.δ]
  linarith

/-- An integer entry bounded in absolute value by a real bound is bounded by its ceiling. -/
theorem abs_le_ceil_of_le {x : ℤ} {B : ℝ} (h : |(x : ℝ)| ≤ B) : |x| ≤ (⌈B⌉₊ : ℤ) := by
  have : ((|x| : ℤ) : ℝ) ≤ ⌈B⌉₊ := by
    rw [Int.cast_abs]
    exact h.trans (Nat.le_ceil B)
  exact_mod_cast this

/-- The bound of a retraction through `ρ` with `‖ρ‖ ≤ Co · max 1 B' ^ No`, where
`B' = max ab (cI · exp T)`: polynomial in `ab` times `exp (No T)`. -/
theorem retractBound_le {X ab eρ Co cI T : ℝ} {P No : ℕ} (hX : 0 ≤ X) (hT : 0 ≤ T)
    (hρ : eρ ≤ P * (P * (Co * max 1 (max ab (cI * Real.exp T)) ^ No))) :
    X * max 1 ab ^ 4 * max 1 eρ ≤
      X * max 1 (P * (P * Co)) * max 1 cI ^ No * max 1 ab ^ (4 + No) *
        Real.exp (No * T) := by
  have hM : 1 ≤ max 1 ab := le_max_left _ _
  have hE : 1 ≤ Real.exp T := Real.one_le_exp hT
  have hc : 1 ≤ max 1 cI := le_max_left _ _
  have hcE : 1 ≤ max 1 cI * Real.exp T := one_le_mul_of_one_le_of_one_le hc hE
  have hZ : max 1 (max ab (cI * Real.exp T)) ≤ max 1 ab * (max 1 cI * Real.exp T) := by
    refine max_le (one_le_mul_of_one_le_of_one_le hM hcE) (max_le ?_ ?_)
    · have : ab ≤ max 1 ab := le_max_right _ _
      nlinarith
    · have : cI ≤ max 1 cI := le_max_right _ _
      have : cI * Real.exp T ≤ max 1 cI * Real.exp T :=
        mul_le_mul_of_nonneg_right this (Real.exp_pos T).le
      nlinarith
  have hZ1 : (1 : ℝ) ≤ max 1 (max ab (cI * Real.exp T)) := le_max_left _ _
  have hpow : max 1 (max ab (cI * Real.exp T)) ^ No ≤
      max 1 ab ^ No * max 1 cI ^ No * Real.exp (No * T) := by
    rw [Real.exp_nat_mul, ← mul_pow, ← mul_pow, mul_assoc]
    exact pow_le_pow_left₀ (by linarith) hZ No
  have hpow1 : (1 : ℝ) ≤ max 1 (max ab (cI * Real.exp T)) ^ No := one_le_pow₀ hZ1
  have hP : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hρ' : max 1 eρ ≤ max 1 (P * (P * Co)) * max 1 (max ab (cI * Real.exp T)) ^ No := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hpow1) ?_
    calc eρ ≤ P * (P * Co) * max 1 (max ab (cI * Real.exp T)) ^ No := by
          refine hρ.trans (le_of_eq ?_)
          ring
      _ ≤ max 1 (P * (P * Co)) * max 1 (max ab (cI * Real.exp T)) ^ No :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
  have h0 : 0 ≤ X * max 1 ab ^ 4 := mul_nonneg hX (by positivity)
  calc X * max 1 ab ^ 4 * max 1 eρ
      ≤ X * max 1 ab ^ 4 * (max 1 (P * (P * Co)) * max 1 (max ab (cI * Real.exp T)) ^ No) :=
        mul_le_mul_of_nonneg_left hρ' h0
    _ ≤ X * max 1 ab ^ 4 * (max 1 (P * (P * Co)) *
          (max 1 ab ^ No * max 1 cI ^ No * Real.exp (No * T))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow ?_) h0
        exact (zero_le_one.trans (le_max_left _ _))
    _ = X * max 1 (P * (P * Co)) * max 1 cI ^ No * max 1 ab ^ (4 + No) *
          Real.exp (No * T) := by
        rw [pow_add]
        ring

variable {S : MarkedWires.Shape} {h d R : ℕ} {H : Ranks.Hodge h d R}

/-- Lemma 17.1, `trrank.tex` 277 and 289–362: uniform standard facts on the upper row `I`
(`equations`, chart `lastChart`) at an ordinary centre, with the retraction bounds of
`Extension.outputSections'` and `exists_inverse_zero_of_ordinaryAt`. The constants depend only
on the shapes, on the entry bound `C` and on the band. -/
theorem uniform_equations (h3 : GrossBound.equations S H) (L : Groups.FI) {C : ℝ}
    (hC0 : 0 ≤ C) (Bd : Scales.Band) :
    ∃ (K Kd : ℝ) (Na Ne Nd : ℕ), 0 ≤ K ∧ 0 ≤ Kd ∧
      ∀ {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H} {k : ℝ}, 0 ≤ k →
      OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding →
      ∀ {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
        (e : Presentation c L R), CentralFlags e E f energy m → Conversion E f.activeBound →
      ∀ σ : Request h d ⊕ Coeff h d R → L.α → ℤ,
        (∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
          Centres.cutoff f.marker (columnMarker R energy c)) →
        (∀ t k, |(e.matrix t k : ℝ)| ≤ C) → (∀ b l, |(σ b l : ℝ)| ≤ C) → ∀ {Mk : ℕ},
        (∀ x, |f.marker x| ≤ Mk) →
        ∃ (Bt : Tape ℂ (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty))
          (wc : ((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty → ℝ),
          UpperPack H .equations (presentMatrix e
            (shift σ * select (lastLabels (L := L) (h := h) (d := d) (R := R))) (select id)
            (select (Empty.elim : Empty → S.shared.α))) f.active f.dormant Bt f.marker wc
            f.lengths (K * max 1 f.activeBound ^ Na * Real.exp (Ne * k ^ (Bd.α + 10 * Bd.upper)))
            (Kd * max 1 f.dormantBound ^ Nd) ⌈presentBound L h d R C⌉₊ Mk := by
  obtain ⟨Co, No, hO⟩ := Extension.outputSections' (S := S) (H := H)
  have hX := rowConstK_nonneg (S := S) (h := h) (d := d) (R := R) (L := L)
    (D := ((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty) C
  refine ⟨rowConstK S h d R L (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * Co)) *
      max 1 ((Fintype.card S.inputs.α + 1 : ℝ) * (Fintype.card S.equations.α : ℝ) ^ 2) ^ No,
    rowConstK S h d R L (((L.α ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ Empty) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * 2)),
    4 + No, No * 2, 4, by positivity, by positivity, ?_⟩
  intro K' c A k hk hA b E f energy m e g conv σ lift hC hσ Mk hMk
  obtain ⟨PZ, hPF, hPfix, hPrange⟩ := exists_kernelProj e g.activeFrame
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  have hab := conv.one_le
  have hs : 0 ≤ k ^ (Bd.α + 10 * Bd.upper) := Real.rpow_nonneg hk _
  refine ⟨_, _, UpperPack.of_rowTape (a := .equations) e g (fun _ hq => rowSpace_output hq)
    hPF hPfix hPrange (last_injective e σ) (last_rowRange e σ)
    (fun j => (Nat.sub_le _ _).trans (equations_rank E j))
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _)
      hC0 hC hσ t j)) hMk
    (g.present_cutoff lift lastLabels_injective Function.injective_id (fun x => x.elim))
    (fun t => ?_) (fun t => ?_) (h3 e g hPF hPfix hPrange σ hFa hFd)⟩
  · obtain ⟨ρ, hfix, hinto, hρb⟩ := hO .zero true false false (fun h => Preliminary.noConfusion h)
      A E (max f.activeBound ((Fintype.card S.inputs.α + 1 : ℝ) *
        (Fintype.card S.equations.α : ℝ) ^ 2 * Real.exp (2 * k ^ (Bd.α + 10 * Bd.upper))))
      (conv.mono (le_max_left _ _)) (fun j => (conv.output j).trans (le_max_left _ _))
      (fun i => Outputs.exists_inverse_zero_of_ordinaryAt A hA i (le_max_right _ _)) false t
    refine (retracts_last_active e σ g t le_rfl hfix hinto hC0 hC hσ).mono ?_
    refine (rowConst_le (by linarith) (entrySum_nonneg ρ)).trans ?_
    refine (retractBound_le hX (by positivity) (entrySum_le hρb)).trans
      (le_of_eq ?_)
    rw [show ((No * 2 : ℕ) : ℝ) * k ^ (Bd.α + 10 * Bd.upper) =
      No * (2 * k ^ (Bd.α + 10 * Bd.upper)) by push_cast; ring]
  · refine (retracts_last_dormant e σ g t hC0 hC hσ).mono ?_
    refine (rowConst_le g.dormantFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    ring

/-- `retractBound_le` without the exponential factor (`cI = 0`, `T = 0`). -/
theorem retractBound_le_pow {X ab eρ Co : ℝ} {P No : ℕ} (hX : 0 ≤ X) (hab : 0 ≤ ab)
    (hρ : eρ ≤ P * (P * (Co * max 1 ab ^ No))) (s : ℝ) :
    X * max 1 ab ^ 4 * max 1 eρ ≤
      X * max 1 (P * (P * Co)) * max 1 ab ^ (4 + No) * Real.exp (((0 : ℕ) : ℝ) * s) := by
  have h := retractBound_le (cI := 0) (T := 0) hX le_rfl
    (by rwa [zero_mul, max_eq_left hab] :
      eρ ≤ P * (P * (Co * max 1 (max ab (0 * Real.exp 0)) ^ No)))
  simpa using h

/-- The entries of a selection matrix are bounded by `1`. -/
private theorem abs_select_le_one {T D : Type} [DecidableEq T] (σ : D → T) (t : T) (j : D) :
    |select σ t j| ≤ ((1 : ℕ) : ℤ) := by
  have := abs_select_le σ t j
  exact_mod_cast this

/-- At an ordinary centre the common point has norm at most `exp (k ^ (α + 10 upper))`. -/
theorem norm_common_le {A : HodgeData S H} {Bd : Scales.Band} {k : ℝ} (hk : 0 ≤ k)
    (hA : OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding) :
    max 1 ‖A.jets.common‖ ≤ Real.exp (k ^ (Bd.α + 10 * Bd.upper)) := by
  have hE : 1 ≤ Real.exp (k ^ (Bd.α + 10 * Bd.upper)) :=
    Real.one_le_exp (Real.rpow_nonneg hk _)
  refine max_le hE ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun j => ?_)
  exact MarkedPivots.norm_upper (hA.centre j)

/-- Lemma 17.1, `trrank.tex` 278 and 289–362: uniform standard facts on the upper row `P_c`
(`pc`, chart `pcChart`), with the retraction bounds of `Extension.outputSections'` and
`exists_inverse_constant`. -/
theorem uniform_pc (h3 : GrossBound.pc S H) (L : Groups.FI) {C : ℝ} (hC0 : 0 ≤ C)
    (e₀ : ℝ) :
    ∃ (K Kd : ℝ) (Na Ne Nd : ℕ), 0 ≤ K ∧ 0 ≤ Kd ∧
      ∀ {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H} (k : ℝ)
        {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
        (e : Presentation c L R), CentralFlags e E f energy m → Conversion E f.activeBound →
      ∀ σ : Request h d ⊕ Coeff h d R → L.α → ℤ,
        (∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
          Centres.cutoff f.marker (columnMarker R energy c)) →
        (∀ t k, |(e.matrix t k : ℝ)| ≤ C) → (∀ b l, |(σ b l : ℝ)| ≤ C) → ∀ {Mk : ℕ},
        (∀ x, |f.marker x| ≤ Mk) →
        ∃ (Bt : Tape ℂ (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty))
          (wc : ((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty → ℝ),
          UpperPack H .pc (presentMatrix e
            (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
            (select (Empty.elim : Empty → S.equations.α))
            (select (Empty.elim : Empty → S.shared.α))) f.active f.dormant Bt f.marker wc
            f.lengths (K * max 1 f.activeBound ^ Na * Real.exp (Ne * k ^ e₀))
            (Kd * max 1 f.dormantBound ^ Nd) ⌈presentBound L h d R C⌉₊ Mk := by
  obtain ⟨Co, No, hO⟩ := Extension.outputSections' (S := S) (H := H)
  have hX := rowConstK_nonneg (S := S) (h := h) (d := d) (R := R) (L := L)
    (D := ((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty) C
  refine ⟨rowConstK S h d R L (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * Co)),
    rowConstK S h d R L (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Empty) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * 2)),
    4 + No, 0, 4, by positivity, by positivity, ?_⟩
  intro K' c A k b E f energy m e g conv σ lift hC hσ Mk hMk
  obtain ⟨PZ, hPF, hPfix, hPrange⟩ := exists_kernelProj e g.activeFrame
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  have hab := conv.one_le
  refine ⟨_, _, UpperPack.of_rowTape (a := .pc) e g (fun _ hq => rowSpace_output hq)
    hPF hPfix hPrange (pc_injective e σ) (pc_rowRange e σ)
    (fun j => (Nat.sub_le _ _).trans (pc_rank E j))
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _)
      hC0 hC hσ t j)) hMk
    (g.present_cutoff lift pcLabels_injective (fun x => x.elim) (fun x => x.elim))
    (fun t => ?_) (fun t => ?_) (h3 e g hPF hPfix hPrange σ hFa hFd)⟩
  · obtain ⟨ρ, hfix, hinto, hρb⟩ := hO .constant false false false
      (fun h => Preliminary.noConfusion h) A E f.activeBound conv conv.output
      (fun i => Outputs.exists_inverse_constant A i hab) false t
    refine (retracts_pc_active e σ g t le_rfl hfix hinto hC0 hC hσ).mono ?_
    exact (rowConst_le (by linarith) (entrySum_nonneg ρ)).trans
      (retractBound_le_pow hX (by linarith) (entrySum_le hρb) _)
  · refine (retracts_pc_dormant e σ g t hC0 hC hσ).mono ?_
    refine (rowConst_le g.dormantFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    ring

/-- Lemma 17.1, `trrank.tex` 280 and 289–362: uniform standard facts on the upper row `top`
(chart `topChart`), whose retractions need no change of the output (`ρ = 1`). -/
theorem uniform_top (h3 : GrossBound.top S H) (L : Groups.FI) {C : ℝ} (hC0 : 0 ≤ C)
    (e₀ : ℝ) :
    ∃ (K Kd : ℝ) (Na Ne Nd : ℕ), 0 ≤ K ∧ 0 ≤ Kd ∧
      ∀ {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H} (k : ℝ)
        {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
        (e : Presentation c L R), CentralFlags e E f energy m →
      ∀ σ : Request h d ⊕ Coeff h d R → L.α → ℤ,
        (∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
          Centres.cutoff f.marker (columnMarker R energy c)) →
        (∀ t k, |(e.matrix t k : ℝ)| ≤ C) → (∀ b l, |(σ b l : ℝ)| ≤ C) → ∀ {Mk : ℕ},
        (∀ x, |f.marker x| ≤ Mk) →
        ∃ (Bt : Tape ℂ ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α))
          (wc : (Source L h d R ⊕ S.equations.α) ⊕ S.shared.α → ℝ),
          UpperPack H .top (presentMatrix e (shift σ * select (id : Source L h d R → _))
            (select id) (select (id : S.shared.α → S.shared.α))) f.active f.dormant Bt f.marker
            wc f.lengths (K * max 1 f.activeBound ^ Na * Real.exp (Ne * k ^ e₀))
            (Kd * max 1 f.dormantBound ^ Nd) ⌈presentBound L h d R C⌉₊ Mk := by
  have hX := rowConstK_nonneg (S := S) (h := h) (d := d) (R := R) (L := L)
    (D := (Source L h d R ⊕ S.equations.α) ⊕ S.shared.α) C
  refine ⟨rowConstK S h d R L ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α) C *
      max 1 (Fintype.card (Param S h d R) : ℝ),
    rowConstK S h d R L ((Source L h d R ⊕ S.equations.α) ⊕ S.shared.α) C *
      max 1 (Fintype.card (Param S h d R) : ℝ),
    4, 0, 4, by positivity, by positivity, ?_⟩
  intro K' c A k b E f energy m e g σ lift hC hσ Mk hMk
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  refine ⟨_, _, UpperPack.of_pull (a := .top) (g.antitone e).1 (g.antitone e).2
    (top_injective e σ) (fun _ => rfl)
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _)
      hC0 hC hσ t j)) hMk
    (g.present_cutoff lift Function.injective_id Function.injective_id Function.injective_id)
    (fun t => ?_) (fun t => ?_) (h3 e g σ hFa hFd)⟩
  · refine (retracts_top_active e σ g t hC0 hC hσ).mono ?_
    refine (rowConst_le g.activeFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    rw [Nat.cast_zero, zero_mul, Real.exp_zero]
    ring
  · refine (retracts_top_dormant e σ g t hC0 hC hσ).mono ?_
    refine (rowConst_le g.dormantFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    ring

/-- Lemma 17.1, `trrank.tex` 282 and 289–362: uniform standard facts on the upper scalar row
`CX` (chart `cxChart`) at an ordinary centre, with the retraction bounds of
`Extension.outputSections'` and `exists_inverse_cx_of_le`. -/
theorem uniform_CX (h3 : GrossBound.CX S H) (L : Groups.FI) (C : ℝ) (Bd : Scales.Band) :
    ∃ (K Kd : ℝ) (Na Ne Nd : ℕ), 0 ≤ K ∧ 0 ≤ Kd ∧
      ∀ {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H} {k : ℝ}, 0 ≤ k →
      OrdinaryAt Bd k R A.jets.ordinary A.jets.ordinaryEquationColumn A.jets.embedding →
      ∀ {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
        (e : Presentation c L R), CentralFlags e E f energy m → Conversion E f.activeBound →
        (∀ t k, |(e.matrix t k : ℝ)| ≤ C) → ∀ {Mk : ℕ}, (∀ x, |f.marker x| ≤ Mk) →
        ∃ (Bt : Tape ℂ (Unit ⊕ S.inputs.α)) (wc : Unit ⊕ S.inputs.α → ℝ),
          UpperPack H .CX (select (cxLabels (S := S)))
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant) Bt (f.marker ∘ Sum.inr) wc
            f.lengths (K * max 1 f.activeBound ^ Na * Real.exp (Ne * k ^ (Bd.α + 10 * Bd.upper)))
            (Kd * max 1 f.dormantBound ^ Nd) 1 Mk := by
  obtain ⟨Co, No, hO⟩ := Extension.outputSections' (S := S) (H := H)
  have hX := scalarConstK_nonneg (S := S) (h := h) (d := d) (R := R) (L := L)
    (D := Unit ⊕ S.inputs.α) C
  have hcX : (0 : ℝ) ≤ (Fintype.card S.inputs.α + 1 + R) * ((Fintype.card S.inputs.α + 1) *
      (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R) := by positivity
  refine ⟨scalarConstK S h d R L (Unit ⊕ S.inputs.α) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * Co)) *
      max 1 ((Fintype.card S.inputs.α + 1 + R : ℝ) * ((Fintype.card S.inputs.α + 1) *
        (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R)) ^ No,
    scalarConstK S h d R L (Unit ⊕ S.inputs.α) C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * 2)),
    4 + No, No * R, 4, by positivity, by positivity, ?_⟩
  intro K' c A k hk hA b E f energy m e g conv hC Mk hMk
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  have hab := conv.one_le
  have hs : 0 ≤ k ^ (Bd.α + 10 * Bd.upper) := Real.rpow_nonneg hk _
  refine ⟨_, _, UpperPack.of_scalarTape (a := .CX) e g (fun _ hq => rowSpace_scalar hq)
    (select_mulVec_injective cxLabels_injective) (cx_rowRange e)
    (fun j => (Nat.sub_le _ _).trans (cx_rank j)) (abs_select_le_one _) hMk
    (select_cutoff cxLabels_injective _) (fun t => ?_) (fun t => ?_) (h3 e g hFa hFd)⟩
  · have hin : (Fintype.card S.inputs.α + 1 + R) * ((Fintype.card S.inputs.α + 1) *
        (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R) * max 1 ‖A.jets.common‖ ^ R ≤
        max f.activeBound ((Fintype.card S.inputs.α + 1 + R) * ((Fintype.card S.inputs.α + 1) *
          (2 * (Fintype.card S.inputs.α + 1)) ^ R + R * 2 ^ R) *
          Real.exp (R * k ^ (Bd.α + 10 * Bd.upper))) := by
      refine le_trans ?_ (le_max_right _ _)
      refine mul_le_mul_of_nonneg_left ?_ hcX
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) (norm_common_le hk hA) R
    obtain ⟨ρ, hfix, hinto, hρb⟩ := hO .scalar false true true
      (fun h => Preliminary.noConfusion h) A E _ (conv.mono (le_max_left _ _))
      (fun j => (conv.output j).trans (le_max_left _ _))
      (fun i => Outputs.exists_inverse_cx_of_le A i hin) false t
    refine (retracts_cx_active e g t le_rfl hfix hinto hC).mono ?_
    refine (scalarConst_le (by linarith) (entrySum_nonneg ρ)).trans ?_
    refine (retractBound_le hX (by positivity) (entrySum_le hρb)).trans (le_of_eq ?_)
    rw [show ((No * R : ℕ) : ℝ) * k ^ (Bd.α + 10 * Bd.upper) =
      No * (R * k ^ (Bd.α + 10 * Bd.upper)) by push_cast; ring]
  · refine (retracts_cx_dormant e g t hC).mono ?_
    refine (scalarConst_le g.dormantFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    ring

/-- Lemma 17.1, `trrank.tex` 283 and 289–362: uniform standard facts on the upper scalar row
`C` (chart `cChart`), with the retraction bounds of `Extension.outputSections'` and
`exists_inverse_c`. -/
theorem uniform_C (h3 : GrossBound.C S H) (L : Groups.FI) (C e₀ : ℝ) :
    ∃ (K Kd : ℝ) (Na Ne Nd : ℕ), 0 ≤ K ∧ 0 ≤ Kd ∧
      ∀ {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H} (k : ℝ)
        {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
        (e : Presentation c L R), CentralFlags e E f energy m → Conversion E f.activeBound →
        (∀ t k, |(e.matrix t k : ℝ)| ≤ C) → ∀ {Mk : ℕ}, (∀ x, |f.marker x| ≤ Mk) →
        ∃ (Bt : Tape ℂ Unit) (wc : Unit → ℝ),
          UpperPack H .C (select (cLabels (S := S)))
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
            (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant) Bt (f.marker ∘ Sum.inr) wc
            f.lengths (K * max 1 f.activeBound ^ Na * Real.exp (Ne * k ^ e₀))
            (Kd * max 1 f.dormantBound ^ Nd) 1 Mk := by
  obtain ⟨Co, No, hO⟩ := Extension.outputSections' (S := S) (H := H)
  have hX := scalarConstK_nonneg (S := S) (h := h) (d := d) (R := R) (L := L) (D := Unit) C
  refine ⟨scalarConstK S h d R L Unit C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * Co)),
    scalarConstK S h d R L Unit C *
      max 1 ((Fintype.card (Param S h d R) : ℝ) * (Fintype.card (Param S h d R) * 2)),
    4 + No, 0, 4, by positivity, by positivity, ?_⟩
  intro K' c A k b E f energy m e g conv hC Mk hMk
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  have hab := conv.one_le
  refine ⟨_, _, UpperPack.of_scalarTape (a := .C) e g (fun _ hq => rowSpace_scalar hq)
    (select_mulVec_injective cLabels_injective) (c_rowRange e)
    (fun j => (Nat.sub_le _ _).trans (c_rank j)) (abs_select_le_one _) hMk
    (select_cutoff cLabels_injective _) (fun t => ?_) (fun t => ?_) (h3 e g hFa hFd)⟩
  · obtain ⟨ρ, hfix, hinto, hρb⟩ := hO .scalar false true false
      (fun h => Preliminary.noConfusion h) A E f.activeBound conv conv.output
      (fun i => Outputs.exists_inverse_c A i hab) false t
    refine (retracts_c_active e g t le_rfl hfix hinto hC).mono ?_
    exact (scalarConst_le (by linarith) (entrySum_nonneg ρ)).trans
      (retractBound_le_pow hX (by linarith) (entrySum_le hρb) _)
  · refine (retracts_c_dormant e g t hC).mono ?_
    refine (scalarConst_le g.dormantFrame.bound_nonneg (by positivity)).trans (le_of_eq ?_)
    ring

/-- Lemma 17.1, `trrank.tex` 276 and 289–362: the standard facts on the lower row `PI` (chart
`startChart`). -/
theorem lower_PI (h3 : GrossBound.PI S H) {L : Groups.FI} {C : ℝ} (hC0 : 0 ≤ C)
    {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      Centres.cutoff f.marker (columnMarker R energy c))
    (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) {Mk : ℕ}
    (hMk : ∀ x, |f.marker x| ≤ Mk) :
    ∃ (Bt : Tape ℂ ((Source L h d R ⊕ S.equations.α) ⊕ Empty))
      (wc : (Source L h d R ⊕ S.equations.α) ⊕ Empty → ℝ),
      LowerPack H .PI (presentMatrix e (shift σ * select (id : Source L h d R → _))
        (select id) (select (Empty.elim : Empty → S.shared.α))) f.active f.dormant Bt f.marker
        wc f.lengths ⌈presentBound L h d R C⌉₊ Mk := by
  obtain ⟨PZ, hPF, hPfix, hPrange⟩ := exists_kernelProj e g.activeFrame
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  exact ⟨_, _, LowerPack.of_rowTape (a := .PI) e g (fun _ hq => rowSpace_output hq)
    hPF hPfix hPrange (start_injective e σ) (start_rowRange e σ)
    (fun j => pi_rank j (matchSpace_le E _ j))
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _)
      hC0 hC hσ t j)) hMk
    (g.present_cutoff lift Function.injective_id Function.injective_id (fun x => x.elim))
    (h3 e g hPF hPfix hPrange σ hFa hFd)⟩

/-- Lemma 17.1, `trrank.tex` 279 and 289–362: the standard facts on the lower row `P_c C`
(chart `pcCChart`). -/
theorem lower_pcC (h3 : GrossBound.pcC S H) {L : Groups.FI} {C : ℝ} (hC0 : 0 ≤ C)
    {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      Centres.cutoff f.marker (columnMarker R energy c))
    (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) {Mk : ℕ}
    (hMk : ∀ x, |f.marker x| ≤ Mk) :
    ∃ (Bt : Tape ℂ (((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Unit))
      (wc : ((L.α ⊕ Unit ⊕ Coeff h d R) ⊕ Empty) ⊕ Unit → ℝ),
      LowerPack H .pcC (presentMatrix e
        (shift σ * select (pcLabels (L := L) (h := h) (d := d) (R := R)))
        (select (Empty.elim : Empty → S.equations.α)) (select (cLabels (S := S)))) f.active
        f.dormant Bt f.marker wc f.lengths ⌈presentBound L h d R C⌉₊ Mk := by
  obtain ⟨PZ, hPF, hPfix, hPrange⟩ := exists_kernelProj e g.activeFrame
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  exact ⟨_, _, LowerPack.of_rowTape (a := .pcC) e g (fun _ hq => rowSpace_output hq)
    hPF hPfix hPrange (pcC_injective e σ) (pcC_rowRange e σ)
    (fun j => pcC_rank j (matchSpace_le E _ j))
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) (abs_select_le _)
      hC0 hC hσ t j)) hMk
    (g.present_cutoff lift pcLabels_injective (fun x => x.elim) cLabels_injective)
    (h3 e g hPF hPfix hPrange σ hFa hFd)⟩

/-- Lemma 17.1, `trrank.tex` 281 and 289–362: the standard facts on the lower arc row `G`
(chart `phChart`). -/
theorem lower_G (h3 : GrossBound.G S H) {L : Groups.FI} {C : ℝ} (hC0 : 0 ≤ C)
    {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H}
    {b : Location A true} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R) (g : CentralFlags e E f energy m)
    (σ : Request h d ⊕ Coeff h d R → L.α → ℤ)
    (lift : ∀ c, e.vector (fun l => (σ c l : ℂ)) (unitP c) (unitD c) 0 0 0 0 0 ∈
      Centres.cutoff f.marker (columnMarker R energy c))
    (hC : ∀ t k, |(e.matrix t k : ℝ)| ≤ C) (hσ : ∀ b l, |(σ b l : ℝ)| ≤ C) {Mk : ℕ}
    (hMk : ∀ x, |f.marker x| ≤ Mk) :
    ∃ (Bt : Tape ℂ (((L.α ⊕ NonOrigin h d ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ S.inputs.α))
      (wc : ((L.α ⊕ NonOrigin h d ⊕ Coeff h d R) ⊕ S.equations.α) ⊕ S.inputs.α → ℝ),
      LowerPack H .G (presentMatrix e
        (shift σ * select (phLabels (L := L) (h := h) (d := d) (R := R))) (select id)
        oppositeMatrix) f.active f.dormant Bt f.marker wc f.lengths ⌈presentBound L h d R C⌉₊
        Mk := by
  obtain ⟨PZ, hPF, hPfix, hPrange⟩ := exists_kernelProj e g.activeFrame
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  exact ⟨_, _, LowerPack.of_rowTape (a := .G) (Sq := arcSpace) e g (fun _ hq => hq.2.2.2)
    hPF hPfix hPrange (ph_injective e σ) (ph_rowRange e σ)
    (fun j => g_rank j (matchSpace_le E _ j))
    (fun t j => abs_le_ceil_of_le (presentMatrix_bound e σ _ (abs_select_le _) abs_opposite_le
      hC0 hC hσ t j)) hMk (g.ph_cutoff lift) (h3 e g hPF hPfix hPrange σ hFa hFd)⟩

/-- Lemma 17.1, `trrank.tex` 284 and 289–362: the standard facts on the lower scalar row `CXO`
(chart `cxoChart`). -/
theorem lower_CXO (h3 : GrossBound.CXO S H) {L : Groups.FI}
    {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H}
    {b : Location A false} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R) (g : CentralFlags e E f energy m) {Mk : ℕ}
    (hMk : ∀ x, |f.marker x| ≤ Mk) :
    ∃ (Bt : Tape ℂ (Unit ⊕ S.inputs.α ⊕ S.output.α)) (wc : Unit ⊕ S.inputs.α ⊕ S.output.α → ℝ),
      LowerPack H .CXO (select (cxoLabels (S := S)))
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant) Bt (f.marker ∘ Sum.inr) wc
        f.lengths 1 Mk := by
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  exact ⟨_, _, LowerPack.of_pull (a := .CXO) (antitone_pull (g.antitone e).1)
    (antitone_pull (g.antitone e).2) (select_mulVec_injective cxoLabels_injective) (fun _ => le_rfl)
    (abs_select_le_one _) (fun x => hMk (.inr x)) (select_cutoff cxoLabels_injective _)
    (h3 e g hFa hFd)⟩

/-- Lemma 17.1, `trrank.tex` 285 and 289–362: the standard facts on the lower arc row `CN`
(chart `cnChart`). -/
theorem lower_CN (h3 : GrossBound.CN S H) {L : Groups.FI}
    {K' : Region} {c : MarkedWires.Central S K' h d} {A : HodgeData S H}
    {b : Location A true} {E : Extension b} {f : Display S} {energy : ℝ} {m : L.α → ℝ}
    (e : Presentation c L R) (g : CentralFlags e E f energy m) {Mk : ℕ}
    (hMk : ∀ x, |f.marker x| ≤ Mk) :
    ∃ (Bt : Tape ℂ (Unit ⊕ S.inputs.α)) (wc : Unit ⊕ S.inputs.α → ℝ),
      LowerPack H .CN (select (cnLabels (S := S)))
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.active)
        (pull (Groups.matInr S.extra.α S.shared.α ℂ) f.dormant) Bt (f.marker ∘ Sum.inr) wc
        f.lengths 1 Mk := by
  obtain ⟨na, hFa⟩ := g.activeFrame.exists_fits
  obtain ⟨nd, hFd⟩ := g.dormantFrame.exists_fits
  exact ⟨_, _, LowerPack.of_scalarTape (a := .CN) e g (fun _ hq => rowSpace_scalar hq)
    (select_mulVec_injective cnLabels_injective) (cn_rowRange e) (fun j => cn_rank j le_rfl)
    (abs_select_le_one _) hMk (select_cutoff cnLabels_injective _) (h3 e g hFa hFd)⟩

end Uniform

section FlagReads

variable {S : MarkedWires.Shape} {K : Region} {h d R : ℕ} {L : Groups.FI}
  {c : MarkedWires.Central S K h d} {H : Ranks.Hodge h d R} {A : HodgeData S H}
  {arc : Bool} {b : Location A arc} {E : Extension b} {f : Display S} {energy : ℝ}
  {m : L.α → ℝ}

/-- Lemma 17.1, `trrank.tex` 268: a display with central flags reads its lengths with the slope
`lengthConst` and the scalar length of the energy. -/
theorem CentralFlags.reads {e : Presentation c L R} (g : CentralFlags e E f energy m) :
    Reads (lengthConst S h d R L energy m) R energy f where
  antiActive := (g.antitone e).1
  antiDormant := (g.antitone e).2
  growth _ ha hd r η s := g.abs_lengths_le ha hd r η s
  scalar r η := (g.lengths r η).2.scalar

end FlagReads

end

end SectionConjecture.LogBound.JointPlan.Centres

namespace SectionConjecture.LogBound.JointPlan

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice
open scoped Alphabet
open Filter Topology
open Active Active.Stage Realization MeasuredFlags Centres

attribute [local instance] Frame.finite Lifts.finite
  Wires.mainA Wires.mainB Wires.arcA Wires.arcB

variable {S : MarkedWires.Shape} {w u v : ℕ → ℕ} {h d R t c : ℕ}
  {width ε : ℝ} {B : Scales.Band} {U : Ultrafilter (Active.Stage u v c)} {f : Frame S h d}
  {hU : Tendsto Active.Stage.world U.toFilter World.good} {z : (f.lifts w width ε t).Sample}
  {p : f.Sampled w width ε B U R t z}

/-- **Lemma 17.1, row `I`** (`lem:table`, `trrank.tex` 277 and 289–362): the transfer of the
upper row `equations` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.equations (hc : FromCentres hU p) (h3 : GrossBound.equations S p.H) :
    Full p.main .equations p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).U
        ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).s + 1)) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  obtain ⟨K, Kd, Na, Ne, Nd, hK, hKd, hu⟩ := uniform_equations h3 e.left (le_max_right C 0) B
  refine full_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker) (energy := e.energy)
    (C := ⌈presentBound e.left h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊) (Na := Na) (Ne := Ne) (Nd := Nd)
    hU hc.main p.bounded (lastChart f.common ((S.format width).levels ε) w e.main e.mainShift)
    B.exponent_lt hK hKd ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact hu (Nat.cast_nonneg _) (hi j).some.ordinary (e.main i) (hi j).some.commonFlags
      (hi j).some.conversion (e.mainShift i) (hi j).some.commonLift
      (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.1 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `PI`** (`lem:table`, `trrank.tex` 276 and 289–362): the transfer of the
lower row `PI` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.PI (hc : FromCentres hU p) (h3 : GrossBound.PI S p.H) :
    p.main.Full .lower .PI p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).U 0) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  refine full_lower_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker)
    (energy := e.energy) (C := ⌈presentBound e.left h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊)
    hU hc.main p.bounded (startChart f.common ((S.format width).levels ε) w e.main e.mainShift)
    ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact lower_PI h3 (le_max_right C 0) (e.main i) (hi j).some.commonFlags (e.mainShift i)
      (hi j).some.commonLift (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.1 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `P_c`** (`lem:table`, `trrank.tex` 278 and 289–362): the transfer of the
upper row `pc` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.pc (hc : FromCentres hU p) (h3 : GrossBound.pc S p.H) :
    Full p.main .pc p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).present
        ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).layout k).pc
        ⊥) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  obtain ⟨K, Kd, Na, Ne, Nd, hK, hKd, hu⟩ :=
    uniform_pc h3 e.left (le_max_right C 0) (B.α + 10 * B.upper)
  refine full_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker) (energy := e.energy)
    (C := ⌈presentBound e.left h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊) (Na := Na) (Ne := Ne) (Nd := Nd)
    hU hc.main p.bounded (pcChart f.common ((S.format width).levels ε) w e.main e.mainShift)
    B.exponent_lt hK hKd ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact hu (u i : ℝ) (e.main i) (hi j).some.commonFlags (hi j).some.conversion (e.mainShift i)
      (hi j).some.commonLift (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.1 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `P_c C`** (`lem:table`, `trrank.tex` 279 and 289–362): the transfer of the
lower row `pcC` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.pcC (hc : FromCentres hU p) (h3 : GrossBound.pcC S p.H) :
    p.main.Full .lower .pcC p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).present
        ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).layout k).pc
        ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).c) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  refine full_lower_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker)
    (energy := e.energy) (C := ⌈presentBound e.left h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊)
    hU hc.main p.bounded (pcCChart f.common ((S.format width).levels ε) w e.main e.mainShift)
    ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact lower_pcC h3 (le_max_right C 0) (e.main i) (hi j).some.commonFlags (e.mainShift i)
      (hi j).some.commonLift (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.1 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `top`** (`lem:table`, `trrank.tex` 280 and 289–362): the transfer of the
upper row `top` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.top (hc : FromCentres hU p) (h3 : GrossBound.top S p.H) :
    Full p.main .top p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).full) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  obtain ⟨K, Kd, Na, Ne, Nd, hK, hKd, hu⟩ :=
    uniform_top h3 e.left (le_max_right C 0) (B.α + 10 * B.upper)
  refine full_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker) (energy := e.energy)
    (C := ⌈presentBound e.left h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊) (Na := Na) (Ne := Ne) (Nd := Nd)
    hU hc.main p.bounded (topChart f.common ((S.format width).levels ε) w e.main e.mainShift)
    B.exponent_lt hK hKd ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact hu (u i : ℝ) (e.main i) (hi j).some.commonFlags (e.mainShift i)
      (hi j).some.commonLift (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.1 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `G`** (`lem:table`, `trrank.tex` 281 and 289–362): the transfer of the
lower arc row `G` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.G (hc : FromCentres hU p) (h3 : GrossBound.G S p.H) :
    p.arc.Full .lower .G p.H (fun k => ((f.wires w width ε).a k).G) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  refine full_lower_of_packs (G := lengthConst S h d R e.right e.energy e.arcMarker)
    (energy := e.energy) (C := ⌈presentBound e.right h d R (max C 0)⌉₊) (Mk := ⌈M⌉₊)
    hU hc.arc p.bounded
    (phChart f.arc ((S.format width).levels ε) w e.arc e.arcShift e.arcTorsion) ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.arcFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact lower_G h3 (le_max_right C 0) (e.arc i) (hi j).some.arcFlags (e.arcShift i)
      (hi j).some.arcLift (fun t k => (hCi.2.1 t k).trans (le_max_left _ _))
      (fun b l => (hCi.2.2.2 b l).trans (le_max_left _ _))
      (fun x => ((hMi j x).2).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `CX`** (`lem:table`, `trrank.tex` 282 and 289–362): the transfer of the
upper scalar row `CX` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.CX (hc : FromCentres hU p) (h3 : GrossBound.CX S p.H) :
    Scalars p.main .CX p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).cx) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  obtain ⟨K, Kd, Na, Ne, Nd, hK, hKd, hu⟩ := uniform_CX h3 e.left (max C 0) B
  refine scalars_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker)
    (energy := e.energy) (C := 1) (Mk := ⌈M⌉₊) (Na := Na) (Ne := Ne) (Nd := Nd)
    hU hc.main p.bounded (cxChart f.common ((S.format width).levels ε) w)
    B.exponent_lt hK hKd ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact hu (Nat.cast_nonneg _) (hi j).some.ordinary (e.main i) (hi j).some.commonFlags
      (hi j).some.conversion (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `C`** (`lem:table`, `trrank.tex` 283 and 289–362): the transfer of the
upper scalar row `C` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.C (hc : FromCentres hU p) (h3 : GrossBound.C S p.H) :
    Scalars p.main .C p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).c) := by
  obtain ⟨e, ⟨C, hC⟩, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  obtain ⟨K, Kd, Na, Ne, Nd, hK, hKd, hu⟩ := uniform_C h3 e.left (max C 0) (B.α + 10 * B.upper)
  refine scalars_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker)
    (energy := e.energy) (C := 1) (Mk := ⌈M⌉₊) (Na := Na) (Ne := Ne) (Nd := Nd)
    hU hc.main p.bounded (cChart f.common ((S.format width).levels ε) w)
    B.exponent_lt hK hKd ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hC, hM] with i hi hCi hMi j
    exact hu (u i : ℝ) (e.main i) (hi j).some.commonFlags (hi j).some.conversion
      (fun t k => (hCi.1 t k).trans (le_max_left _ _))
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `CXO`** (`lem:table`, `trrank.tex` 284 and 289–362): the transfer of the
lower scalar row `CXO` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.CXO (hc : FromCentres hU p) (h3 : GrossBound.CXO S p.H) :
    p.main.Scalars .lower .CXO p.H (fun k =>
      ((Bands.diagram ⟨S.format width, S.format width⟩ ε (f.wires w width ε).P).r k).cxo) := by
  obtain ⟨e, -, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  refine scalars_lower_of_packs (G := lengthConst S h d R e.left e.energy e.mainMarker)
    (energy := e.energy) (C := 1) (Mk := ⌈M⌉₊)
    hU hc.main p.bounded (cxoChart f.common ((S.format width).levels ε) w) ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.commonFlags.reads
  · filter_upwards [hpair, hM] with i hi hMi j
    exact lower_CXO h3 (e.main i) (hi j).some.commonFlags
      (fun x => ((hMi j x).1).trans (Nat.le_ceil M))

/-- **Lemma 17.1, row `CN`** (`lem:table`, `trrank.tex` 285 and 289–362): the transfer of the
lower arc row `CN` from `FromCentres` and the inequality of step 3 of #1944. -/
theorem FromCentres.CN (hc : FromCentres hU p) (h3 : GrossBound.CN S p.H) :
    p.arc.Scalars .lower .CN p.H (fun k => ((f.wires w width ε).a k).cn) := by
  obtain ⟨e, -, hpair⟩ := hc.frames
  obtain ⟨M, hM⟩ := hc.markers
  refine scalars_lower_of_packs (G := lengthConst S h d R e.right e.energy e.arcMarker)
    (energy := e.energy) (C := 1) (Mk := ⌈M⌉₊)
    hU hc.arc p.bounded (cnChart f.arc ((S.format width).levels ε) w) ?_ ?_
  · filter_upwards [hpair] with i hi j
    exact (hi j).some.arcFlags.reads
  · filter_upwards [hpair, hM] with i hi hMi j
    exact lower_CN h3 (e.arc i) (hi j).some.arcFlags
      (fun x => ((hMi j x).2).trans (Nat.le_ceil M))

/-- **Lemma 17.1** (`lem:table`, `trrank.tex` 268–288, proof 289–362): the ten rank checks
from `FromCentres`. The inequalities of step 3 between gross and raw lengths hold with equality
(`gross_start_eq_raw`, …, `gross_cn_eq_raw`). -/
theorem FromCentres.rankChecks (hc : FromCentres hU p) : RankChecks p := by
  refine ⟨hc.PI ?_, hc.equations ?_, hc.pc ?_, hc.pcC ?_, hc.top ?_, hc.G ?_, hc.CX ?_,
    hc.C ?_, hc.CXO ?_, hc.CN ?_⟩
  · intro _ _ _ _ _ _ _ _ _ e g _ hPF hPfix hPrange σ _ _ hFa hFd r η
    exact (gross_start_eq_raw e g hPF hPfix hPrange σ hFa hFd r η).ge
  · intro _ _ _ _ _ _ _ _ _ e g _ hPF hPfix hPrange σ _ _ hFa hFd r η
    exact (gross_last_eq_raw e g hPF hPfix hPrange σ hFa hFd r η).le
  · intro _ _ _ _ _ _ _ _ _ e g _ hPF hPfix hPrange σ _ _ hFa hFd r η
    exact (gross_pc_eq_raw e g hPF hPfix hPrange σ hFa hFd r η).le
  · intro _ _ _ _ _ _ _ _ _ e g _ hPF hPfix hPrange σ _ _ hFa hFd r η
    exact (gross_pcC_eq_raw e g hPF hPfix hPrange σ hFa hFd r η).ge
  · intro _ _ _ _ _ _ _ _ _ e g σ _ _ hFa hFd r η
    exact (gross_top_eq_raw e g σ hFa hFd r η).le
  · intro _ _ _ _ _ _ _ _ _ e g _ hPF hPfix hPrange σ _ _ hFa hFd r η
    exact (gross_ph_eq_raw e g hPF hPfix hPrange σ hFa hFd r η).ge
  · intro _ _ _ _ _ _ _ _ _ e g _ _ hFa hFd r η
    exact (gross_cx_eq_raw e g hFa hFd r η).le
  · intro _ _ _ _ _ _ _ _ _ e g _ _ hFa hFd r η
    exact (gross_c_eq_raw e g hFa hFd r η).le
  · intro _ _ _ _ _ _ _ _ _ e g _ _ hFa hFd r η
    exact (gross_cxo_eq_raw e g hFa hFd r η).ge
  · intro _ _ _ _ _ _ _ _ _ e g _ _ hFa hFd r η
    exact (gross_cn_eq_raw e g hFa hFd r η).ge

end
end SectionConjecture.LogBound.JointPlan
