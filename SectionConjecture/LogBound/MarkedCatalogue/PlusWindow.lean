import SectionConjecture.LogBound.MarkedCatalogue.LeadReceiver

/-!
# The positive marked test at one sampled window

Lemma 22.1 (`lem:compile5`), (22.3), (23.3) and Proof-InternalSpecialization §8,
"Identify the reading". At the actual tuple supply convergence of the gates and
inverses, the common bank identification, the two replicated last gates, the identity
transfer, the price and the column scalars. Then `FullRows.compiled_positiveAt` gives the
positive marked test of the row at the value of the compiled reading.

`PlusWindow` bundles these hypotheses at one window. It is an inductive proposition,
since some of them are data. The temperature of the price is a parameter, so the receiver
charge of `MarkedCatalogue.Specialization` can be used directly. The leaf identity `hV` is
one of the hypotheses; for the H receiver it is the common leaf/atom identity of #2101.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot
open scoped Classical Kronecker

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K]
  [Fintype J] {I R : Type} {u v : Term (Atom I R)} [Nonempty (Rows u v)] {N' : ℕ}
  {ι : Type} {W : ValuedEnvironment ι} {P : ℕ} [NeZero P] {m : ι → ℕ}
  [∀ i, NeZero (m i)] {X : Reg ι}

/-- **The positive window data of a compiled reading at one window** (§8 of
Proof-InternalSpecialization, "Identify the reading"). The row `d` is the marked full row
of the window. The leaf gates are the frozen units of its atom gates at the tuple
`x j * z_(slot j) ^ wind j`, and the replicated last gates are those of its last gates. The
transfer is the identity, the bell carries the price `Pr` at the temperature of the window,
and `w` are scores of the positive marked test. -/
inductive PlusWindow [ValuedLatticeLaws]
    (A : ValuedReading.Compiled W ((belt P m).prod X) u v) (pp : Fin P)
    (T : Bool → ValuedAction.Gate W X) (Q : ValuedAction.Gate W ((rack m).prod X)) (q : ℝ)
    (k : ι) (d : RowData J K) (box : DenseValueField) (E : LocalPriceExtension p)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ) : Prop where
  | intro
      (temperature : W.t k ≠ 0)
      (transfer : Q.matrix k = 1)
      (sites : (A.bank k).sites.Nonempty)
      (point : I → (Block (A.bank k).W.gen.portLayout J K)ˣ)
      (τ : R → Equiv.Perm (A.bank k).W.gen.portLayout.port)
      (L₁ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
      (L₂ : (Block (A.bank k).W.gen.portLayout J K)ˣ)
      (r : (belt P m) k × X k ≃ (A.bank k).Leg)
      (row : d = ⟨(A.bank k).W.gen.portLayout, I, R, u, v, point, τ, L₁, L₂,
        r.symm ⁻¹' presentSet pp m X k, r.symm ⁻¹' futureSet pp m X k, (A.bank k).sites, sites,
        A.r false, A.r true⟩)
      (hG : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
        (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).val)
      (hG' : ∀ b, AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j)
        (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b).inv)
      (hA₁ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.val)
      (hA₁' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₁.inv)
      (hA₂ : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.val)
      (hA₂' : AbsoluteM σ (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) L₂.inv)
      (plain : (A.bank k).W.Plain r)
      (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
        (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r
        (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b) (hG b) (hG' b))
      (hT₁ : ScanReading.replicate (P * m k) ((T false).matrix k) = frozenUnit E σ
        (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₁ hA₁ hA₁')
      (hT₂ : ScanReading.replicate (P * m k) ((T true).matrix k) = frozenUnit E σ
        (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r L₂ hA₂ hA₂')
      (flag : (A.bank k).sites)
      (w : Cols u v ⊕ Fills → ℂ_[p])
      (hw : ∀ c, w c ≠ 0)
      (charge : W.t k = θ)
      (bell : W.bell k = ⟨W.t k, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
      (scored : (marked (A.bank k).W.gen.portLayout u v point τ L₁ L₂
        (r.symm ⁻¹' presentSet pp m X k) (r.symm ⁻¹' futureSet pp m X k) true (A.bank k).sites
        sites q (A.r false) (A.r true)).test.Scored (.frost box) (W.t k) 0 (E.ι ∘ w))
      : PlusWindow A pp T Q q k d box E σ x wind slot z Pr

namespace PlusWindow

variable [ValuedLatticeLaws] {A : ValuedReading.Compiled W ((belt P m).prod X) u v} {pp : Fin P}
  {T : Bool → ValuedAction.Gate W X} {Q : ValuedAction.Gate W ((rack m).prod X)} {q : ℝ} {k : ι}
  {d : RowData J K} {box : DenseValueField} {E : LocalPriceExtension p} {σ : K →+* ℂ_[p]}
  {x : J → ℂ_[p]} {wind : J → ℕ} {slot : J → Fin N'} {z : UnitGrid.Torus p N'} {θ : ℝ}
  {Pr : NonarchimedeanPrice ℂ_[p] θ}

/-- **The positive marked test at the value of the compiled reading** (Lemma 22.1, (23.3);
`compiled_positiveAt`), with the price at the temperature of the window written as `θ`. -/
theorem positiveAt (h : PlusWindow A pp T Q q k d box E σ x wind slot z Pr) :
    d.PositiveAt q box E σ x wind slot Pr z ((A.reading pp T Q).plus q k) := by
  obtain ⟨hθ, hQ, hY, point, τ, L₁, L₂, r, rfl, hG, hG', hA₁, hA₁', hA₂, hA₂', hW, hV, hT₁, hT₂,
    y, w, hw, rfl, hbell, hsw⟩ := h
  exact compiled_positiveAt A pp T Q q _ _ k hθ rfl rfl hY hQ σ x wind slot z point τ L₁ L₂ hG
    hG' hA₁ hA₁' hA₂ hA₂' E r hW hV hT₁ hT₂ y w hw Pr hbell hsw

/-- The same at a sampled value, for example `(actual l).plus i` of
`ValuedWindow.Samples`, once it is the positive price of the reading at that window. -/
theorem positiveAt_of_eq (h : PlusWindow A pp T Q q k d box E σ x wind slot z Pr) {value : ℝ}
    (hv : value = (A.reading pp T Q).plus q k) :
    d.PositiveAt q box E σ x wind slot Pr z value :=
  hv ▸ h.positiveAt

end PlusWindow

end
end SectionConjecture.LogBound.FullRows
