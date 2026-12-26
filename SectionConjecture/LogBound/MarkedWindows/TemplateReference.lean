import SectionConjecture.LogBound.MarkedWindows.Inputs
import SectionConjecture.LogBound.MarkedWindows.TemplateDigits
import SectionConjecture.LogBound.MarkedWindows.TemplateProducts

/-!
# The reference of a test at the receiver is a product of templates

`blueprint/Proof-TemplateProducts.md` §1 (trmean.tex 21–31 and the proof of `lem:compile5`,
lines 53–60; Addendum, lines 1194–1223, W1): at the receiver the reference `Row.target` of a test
`j`, at its actual schedule, is the product of the templates `R_{B_r}(0, m + r u)` of the digits
`B_r` of the flag of `j`, with the belt and the remaining coordinates at the origin, carried to
the physical register by a conversion `π` from digit to physical coordinates.

* `TapTemplates.Shows.congr`, `TapTemplates.Represents.congr`, `TapTemplates.shows_hallO`: the
  row tests of a point or a presentation may be replaced by equivalent ones, and the origin shows
  the test at zero alone.
* `ValuedProducts.shows_templates`: the shared-label law (`TapTemplates.shows_digit`) on each
  digit, after the factorization, and `TapTemplates.Shows.prod`: the product of the templates of
  heights `e r` shows the digit tests of these heights.
* `TapPrices.realize_reindex`: a point that shows given tests, carried to another register,
  realizes every presentation of the carried tests (`TapPrices.value`, `TapWindows.measured`).
* `MarkedWindows.Row.digits`: the digit coordinates in which the full tests of the flag of `j`
  factor, from `EndpointFlags.Cloud.exists_digits` (`MarkedWindows/TemplateDigits.lean`).
* `MarkedWindows.Row.target_eq_templates`: the reference of a test is the product of the templates
  of the digits of its flag, relabelled to the physical register.

**How it feeds `hy` at the test `j`.** The digits `D`, the remaining coordinates `Y` and the
conversion `π` are chosen for each test. The right-hand side of `target_eq_templates` is a point
of `a.full`, of the form of `hpoint` of `paid_of_templates` for a leaf with the digit registers
`D r`. With the transfer the identity and the last gate the conversion, `Row.Program.right_eq`
(#2794) turns this into the pointwise form of the hypothesis `hy` of the receiver statement at the
test `j`: the right input of the program on `a.target j δ` is this point, a reference leaf `x₁` of
`paid_of_template_ref`.
-/

namespace SectionConjecture.LogBound.TapTemplates

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.ShiftedLattice FlagTests
open Matrix Filter
open PadicSchanuel.LocalWeights
open scoped Classical

section Shows

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X : Safe C.mood}

/-- A point shows any row tests equivalent to those it shows. -/
theorem Shows.congr {x : Hall C X} {R S : ∀ i, Tests (X i)} (hx : Shows x R)
    (h : ∀ i a u v, R i a u v ↔ S i a u v) : Shows x S := by
  have e : R = S := funext fun i => funext fun a => funext fun u => funext fun v =>
    propext (h i a u v)
  exact e ▸ hx

/-- The origin shows the test at zero alone, with no condition on the register. -/
theorem shows_hallO (C : PriceSystem ι) (X : Safe C.mood) :
    Shows (hallO C X) (fun _ a x y => a = 0 → x = y) := by
  refine ⟨vol_roomO C X, Track.wireAt X 0, (Track.lat_wire_zero ..).symm, ?_⟩
  intro i
  change Reads (Gen.wire (0 * C.step i) (X i)) _
  rw [zero_mul]
  refine ⟨id, ?_, fun _ _ _ => Iff.rfl⟩
  rw [Gen.wire_mat]
  ext i j
  simp [one_apply, probe_apply]

end Shows

/-- A presentation represents any row tests equivalent to those it represents. -/
theorem Represents.congr [HasFullValueGroup] {ι : Type} {W : ValuedEnvironment ι} {Z : Frame ι}
    {d : Bulk ι} {p : ValuedPresentation W d Z} {R S : ∀ i, Tests (Z i)} (hp : Represents p R)
    (h : ∀ i a u v, R i a u v ↔ S i a u v) : Represents p S := by
  have e : R = S := funext fun i => funext fun a => funext fun u => funext fun v =>
    propext (h i a u v)
  exact e ▸ hp

end
end SectionConjecture.LogBound.TapTemplates

namespace SectionConjecture.LogBound.ValuedProducts

noncomputable section
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Schanuel.Presentation Schanuel.Circuit FlagTests
open TapTemplates (row Shows digit)

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {m u : ℝ}

/-- **The product of templates shows the digit tests** (`blueprint/Proof-TemplateProducts.md` §1,
the shared-label law applied after the factorization; trmean.tex 28–31). The product
`templates C D (m + e r · u)` of the templates `R_{D r}(0, m + e r · u)` shows, on each digit `r`,
the tests of a shared label with the sites `0` and `(m + l u) · step` for `l ≤ e r`. -/
theorem shows_templates (l : Laced C) (w : FlagTemplateLaws C) (hm : 0 ≤ m) (hu : 0 ≤ u) :
    ∀ {g : ℕ} (D : Fin g → Safe C.mood), (∀ r, (D r).Warm) → ∀ e : Fin g → ℕ,
      Shows (templates C D fun r => m + e r * u)
        (fun i a x y => ∀ r, digit m u (e r) (C.step i) a (x r) (y r))
  | 0, D, _, _ => by
    rw [templates]
    refine (TapTemplates.shows_hallO C (row D)).congr fun i a x y => ?_
    have he : x = y := funext fun j => Fin.elim0 j
    exact ⟨fun _ r => Fin.elim0 r, fun _ _ => he⟩
  | g + 1, D, hD, e => by
    have h := (TapTemplates.shows_digit l w hm hu (hD 0) (e 0)).prod l
      (shows_templates l w hm hu (Fin.tail D) (fun r => hD r.succ) fun r => e r.succ)
    rw [templates]
    refine (h.rows (Y := row D) l fun i => (Fin.consEquiv fun r => D r i).symm).congr
      fun i a x y => ?_
    exact (Fin.forall_fin_succ (P := fun r => digit m u (e r) (C.step i) a (x r) (y r))).symm

/-- **The reference product shows the digit tests and the tests at zero** (`blueprint/
Proof-TemplateProducts.md` §1). The belt and the remaining coordinates at the origin, next to
the product of the templates of heights `e r`, show the test at zero on the belt and on the
remaining coordinates, and the digit tests of `shows_templates` on the digits. -/
theorem shows_reference (l : Laced C) (w : FlagTemplateLaws C) (hm : 0 ≤ m) (hu : 0 ≤ u)
    (B Y : Safe C.mood) {g : ℕ} (D : Fin g → Safe C.mood) (hD : ∀ r, (D r).Warm)
    (e : Fin g → ℕ) :
    Shows (hallO C B ⊠ (templates C D (fun r => m + e r * u) ⊠ hallO C Y))
      (fun i a x y => (a = 0 → x.1 = y.1) ∧
        ((∀ r, digit m u (e r) (C.step i) a (x.2.1 r) (y.2.1 r)) ∧ (a = 0 → x.2.2 = y.2.2))) :=
  (TapTemplates.shows_hallO C B).prod l
    ((shows_templates l w hm hu D hD e).prod l (TapTemplates.shows_hallO C Y))

end
end SectionConjecture.LogBound.ValuedProducts

namespace SectionConjecture.LogBound.TapPrices

noncomputable section
open Matrix
open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation
open PadicSchanuel.LocalWeights PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open PadicSchanuel.LatticeGeometry Schanuel.ShiftedLattice
open OAI.Analysis Filter
open scoped Classical ValuedScan
open ValuedCenter

open PeriodBounds Schanuel.Circuit FlagTests TapTemplates

variable [OperatorBounds] [HasFullValueGroup] {ι : Type} {b : ChargeScale ι}
    {k : DenseValueField} (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (b.t i))
    {X : Safe (b.frost k)}

/-- **A shown point carried to another register realizes the carried tests** (Section 16;
`blueprint/Proof-TemplateProducts.md` §1, "this proves membership in the required component as
well as equality with the centered realization"). If a point `x` of the price space shows the
tests `R`, and a presentation `r` on a register `T` represents the tests `R` carried by `e`, then
`r` is centered in the origin component and its realization is the image of `x` under the
reindexing by `e`. This is `TapPrices.point` across a relabelling of the register. -/
theorem realize_reindex {T : Reg ι} (e : ∀ i, X i ≃ T i) {R : ∀ i, Tests (X i)}
    {x : Hall (PriceSystem.frost b k s p) X} (hx : Shows x R)
    {r : ValuedPresentation (b.envₚ s p) T.bulk T}
    (hr : Represents r fun i t u v => R i t ((e i).symm u) ((e i).symm v)) :
    Here r ∧ realize r = SmallSpaces.reindex s p X.toReg T e x.point := by
  obtain ⟨h₀, q, hq, ht⟩ := hx
  have hF := tests s p ht
  have hv : x.point.val = center (bare s p q).lat := value s p ⟨h₀, q, hq, ht⟩ hF
  have hm := TapWindows.measured e s p hF hr x.point hv
  have h : Here r := by
    unfold Here
    rw [← hm]
    exact Component.same _
  exact ⟨h, Component.ext (h.realized.trans hm.symm)⟩

end
end SectionConjecture.LogBound.TapPrices

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)
open FlagReceivers ArcCharts TapCoordinates
open PeriodBounds.ExactCosts VolumeComparison Arith

attribute [local instance] Row.ne

variable [OperatorBounds]

namespace Row

variable {ι : Type} {β : ChargeScale ι} {s : ι → Side} {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)}

omit [OperatorBounds] in
/-- **The digit coordinates of the flag of a test** (`blueprint/Proof-TemplateProducts.md` §1,
second and third paragraphs; trmean.tex 21–31, "Read the successive restrictions on a flag in
descending order, using the product of the corresponding templates with the converting
permutation on the present only", and the proof of `lem:compile5`, lines 53–60). Take the flag of
the test `j` (`PhysicalWindows.flag`: the terminal flag for H, the source flag otherwise) at the
actual schedule `window` with base zero, levels `0, …, b`, `b = 2 (n + 4)`, and sites
`(m + l u) z_k`. At each cloud index `k` its subgroups `F_0 ⊇ ⋯ ⊇ F_b` (the chain
`Registers.reference j`, antitone with `F_0 = ⊤`) and `F_{b+1} = 0` give the digits
`B_r = (F_r / F_{r+1})^`, `r ≤ b`. Set sections of the restrictions of characters give a
bijection of the characters of the register with `∏_r B_r`, with `χ|_{F_l} = χ'|_{F_l}` if and
only if `b_r(χ) = b_r(χ')` for all `r ≥ l`. Grouped over the string positions, with the fibre of
the label map (`TapCoordinates.fibres`) and the Taylor modes as the remaining coordinates `Y`,
this gives digit registers `D r` and a conversion `π` from digit to physical coordinates in which
the full tests of the flag say exactly: the digit `D r` agrees at zero and at every site
`(m + l u) z_k` with `l ≤ r` (`TapTemplates.digit`), and `Y` agrees at zero. The digits are warm:
their sizes divide powers of the size of `Register Z K`, a power of two allowed by the odd prime
(`TapDistances.allowed`), and they have finite rate by the page bound `hr`. At each index the
charts of `RaySizes.adapted` already give such coordinates, two per column with the heights of
their profile (`RaySizes.same`, `TapCharts.split`, `TapCharts.tests`); here they are grouped by
their heights, cut at `b`.

This needs further decomposition.

Proof: from `EndpointFlags.Cloud.exists_digits`. -/
theorem digits {kd : DenseValueField} (c : Cloud b K C i ι) (v : ∀ k, Paths (c.data k) h d)
    (j : Test) (n : ℕ) {m u v₀ : ℝ}
    (hr : Tendsto (fun k => β.step k ^ 2 * Fintype.card (c.data k).positions.α) β.U (𝓝 v₀)) :
    ∃ (D : Fin (2 * (n + 4) + 1) → Safe (β.frost kd)) (Y : Safe (β.frost kd))
      (π : ∀ k, (row D ◇ Y).toReg k ≃ active c k),
      (∀ r, (D r).Warm) ∧ ∀ k t (x y : (row D ◇ Y).toReg k),
        TapWindows.tested ((PhysicalWindows.flag v j
            (window (β.envₚ s p) (2 * (n + 4)) m u β.step (TapDistances.step s p))).flag k)
          t (π k x) (π k y) ↔
        (∀ r : Fin (2 * (n + 4) + 1), TapTemplates.digit m u r (β.step k) t (x.1 r) (y.1 r)) ∧
          (t = 0 → x.2 = y.2) := by
  unfold PhysicalWindows.flag
  split <;> exact c.exists_digits _ _ _ j _ m u _ _ hr

variable {P : ℕ} [NeZero P]

omit [OperatorBounds] in
/-- The repeated reference represents the full tests of its flag: the belt is read at zero, and
the active register by the taps of the flag (`TapWindows.tested`). -/
theorem represents_repeated (c : Cloud b K C i ι) (m : ι → ℕ) [∀ k, NeZero (m k)]
    (v : ∀ k, Paths (c.data k) h d) (j : Test) (δ : EndpointFlags.Profile (β.envₚ s p))
    (hδ : ∀ k, (δ.schedule k).base = 0) :
    TapTemplates.Represents (repeated m v j δ P).rep (fun k t x y =>
      (t = 0 → x.1 = y.1) ∧ TapWindows.tested ((PhysicalWindows.flag v j δ).flag k) t x.2 y.2) := by
  intro k
  have : Nonempty (c.labels k) := (c.data k).live
  exact ⟨_, rfl, (TapWindows.idle (U := belt P m k)).prod
    (TapWindows.probe_tests _ (PhysicalWindows.base v j δ hδ k))⟩

variable {Xc : Type} [PseudoMetricSpace Xc]

/-- **The reference of a test at the receiver is a product of templates**
(`blueprint/Proof-TemplateProducts.md` §1; trmean.tex 21–31 and the proof of `lem:compile5`,
lines 53–60; Addendum, lines 1194–1223, W1; `blueprint/Proof-NativePanel.md` §4). Take a row, the
test `j` and its actual schedule: base zero, levels `0, …, b` with `b = 2 (n + 4)`, and sites
`(m + r u) z_i` with `u = k T t`, and the page count of `Row.reference`. Write `F_0 ⊇ ⋯ ⊇ F_b`
for the subgroups tested by the flag of `j` (the terminal flag for `H`, the source flag
otherwise), and `B_r` for the dual of `F_r / F_{r+1}` grouped over the string positions. Set
sections give digit coordinates in which the full tests say that the digit `B_r` agrees at zero
and at every site `(m + l u) z_i` with `l ≤ r`, and that the remaining coordinates `Y` agree at
zero (`Row.digits`). By the shared-label law applied after this factorization
(`ValuedProducts.shows_templates`), and `TapPrices.point` across the relabelling
(`TapPrices.realize_reindex`), the reference `Row.target` is the product of the templates
`R_{B_r}(0, m + r u)` with the belt and `Y` at the origin, carried to the physical register by the
conversion `π` from digit to physical coordinates.

The point on the right is of the form of `hpoint` of `paid_of_templates` for a leaf with the
digit registers `B_r`, so with `Program.right_eq` this is the right half of W1 at the receiver.
The digits and the conversion depend on the test. Where `Row.reference` gives the membership
`TapPrices.Here` of the same reference, this identifies the reference with the template product,
and it needs neither the split chart nor its ingress.

Proof: from `Row.digits`, `ValuedProducts.shows_reference` and `TapPrices.realize_reindex`. -/
theorem target_eq_templates {kd : DenseValueField} (a : Row b K C i h d P (β.envₚ s p) Xc)
    (n : ℕ) (hl : Laced (PriceSystem.frost β kd s p))
    (w : FlagTemplateLaws (PriceSystem.frost β kd s p))
    {m k T t : ℝ} {l : ℕ} (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (τ : ι → ℕ) (ht : ∀ i, β.step i = VolumeComparison.tick (τ i))
    (hc : ∀ᶠ i in β.U, Fintype.card (a.run.data i).positions.α =
      pageLen (fun j => (τ j).succ) l i) (j : Test) :
    ∃ (D : Fin (2 * (n + 4) + 1) → Safe (β.frost kd)) (Y : Safe (β.frost kd))
      (π : ∀ i, (row D ◇ Y).toReg i ≃ active a.run i),
      (∀ r, (D r).Warm) ∧
      a.target j (window (β.envₚ s p) (2 * (n + 4)) m (k * T * t) β.step
          (TapDistances.step s p)) =
        SmallSpaces.reindex s p ((belt P a.m).prod (row D ◇ Y).toReg)
          ((belt P a.m).prod (active a.run)) (fun i => (Equiv.refl _).prodCongr (π i))
          (hallO (PriceSystem.frost β kd s p) ((belt P a.m).safe (β.frost kd)) ⊠
            (templates (PriceSystem.frost β kd s p) D (fun r => m + r * (k * T * t)) ⊠
              hallO (PriceSystem.frost β kd s p) Y)).point := by
  have hr : Tendsto (fun i => β.step i ^ 2 * Fintype.card (a.run.data i).positions.α)
      β.U (𝓝 ((2 : ℝ) ^ l)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc] with i hi
    rw [hi, ht, VolumeComparison.tick_sq, pageLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_comm ((↑(τ i).succ : ℝ)⁻¹), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  obtain ⟨D, Y, π, hD, hπ⟩ := digits (kd := kd) (s := s) (p := p) a.run a.paths j n
    (m := m) (u := k * T * t) hr
  refine ⟨D, Y, π, hD, ?_⟩
  have hx := shows_reference hl w hm hu ((belt P a.m).safe (β.frost kd)) Y D hD fun r => r.val
  show TapPrices.realize (repeated a.m a.paths j
      (window (β.envₚ s p) (2 * (n + 4)) m (k * T * t) β.step (TapDistances.step s p)) P).rep = _
  refine (TapPrices.realize_reindex s p (X := (belt P a.m).safe (β.frost kd) ◇ (row D ◇ Y))
    (T := (belt P a.m).prod (active a.run)) (fun i => (Equiv.refl _).prodCongr (π i)) hx ?_).2
  refine TapTemplates.Represents.congr (represents_repeated a.run a.m a.paths j _ (P := P)
    fun _ => rfl) fun i t x y => ?_
  have key := hπ i t ((π i).symm x.2) ((π i).symm y.2)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
  exact and_congr Iff.rfl key

end Row

end
end SectionConjecture.LogBound.MarkedWindows
