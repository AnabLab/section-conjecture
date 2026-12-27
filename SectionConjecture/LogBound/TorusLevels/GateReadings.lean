import SectionConjecture.LogBound.MarkedCatalogue.LeadReceiver
import SectionConjecture.LogBound.TorusLevels.ScoredReceiver

/-!
# Gate identities for the two prices of the registered row

Trmean 190–205 and trsync 165–176. Use the gate identities at a
single sample. The negative identity is independent of both last gates
and the transfer. Both prices use the site and weights of the hub list.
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

open PriceRows

variable [ValuedLatticeLaws] (A : ValuedReading.Compiled W ((belt P m).prod X) u v)
    (pp : Fin P) (T : Bool → ValuedAction.Gate W X)
    (Q : ValuedAction.Gate W ((rack m).prod X))
    (q : ℝ) (k : ι) (d : RowData J K) (E : LocalPriceExtension p)
    (σ : K →+* ℂ_[p]) (x : J → ℂ_[p]) (wind : J → ℕ) (slot : J → Fin N')
    (z : UnitGrid.Torus p N') {θ : ℝ} (Pr : NonarchimedeanPrice ℂ_[p] θ)

/-- The internal price at the common sample, including for the
replacement negative row at H. -/
theorem compiled_hub_minus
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
    (plain : (A.bank k).W.Plain r)
    (hV : ∀ b, (A.V b).matrix k = frozenUnit E σ
      (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) r
      (atomGate point (fun j => glPerm (Puiseux J K) (τ j)) b) (hG b) (hG' b))
    (charge : W.t k = θ)
    (bell : W.bell k = ⟨W.t k, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (scored : (d.mark false q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p (d.mark false q).test.score θ)) :
    (ValuedWindow.strike (ValuedReading.atWindow pp A.family) q).minus k =
      (d.hub q false σ x wind slot Pr).limit z := by
  subst θ d
  exact compiled_minus_eq_marked (box := .full) A pp (fun _ => ValuedAction.Gate.identity W X)
    (ValuedAction.Gate.identity W _) q _ _ k (W.t_pos k).ne' rfl rfl sites
    σ x wind slot z point τ L₁ L₂ hG hG' E r plain hV _ _
    (fun _ => padicRound_ne_zero p _) Pr bell scored

/-- The common positive price uses the two replicated last gates at
the same bank and the identity transfer. -/
theorem compiled_hub_plus (transfer : Q.matrix k = 1)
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
    (charge : W.t k = θ)
    (bell : W.bell k = ⟨W.t k, E.up (RowLaws.Parameters.atCharge Pr charge.symm), .east⟩)
    (scored : (d.mark true q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p (d.mark true q).test.score θ)) :
    (A.reading pp T Q).plus q k = (d.hub q true σ x wind slot Pr).limit z := by
  subst θ d
  exact compiled_plus_eq_marked (box := .full) A pp T Q q _ _ k (W.t_pos k).ne' rfl rfl
    sites transfer σ x wind slot z point τ L₁ L₂ hG hG' hA₁ hA₁' hA₂ hA₂'
    E r plain hV hT₁ hT₂ _ _ (fun _ => padicRound_ne_zero p _) Pr bell scored

omit [ValuedLatticeLaws] in
/-- At H the positive test uses the chosen roots, while the same
site and scalar vector witness the one-sided comparison. -/
theorem positiveAt_of_hub {value : ℝ}
    (scored : (d.mark true q).test.Scored (.frost .full) θ 0
      (E.ι ∘ frostScalars p (d.mark true q).test.score θ))
    (eq : value = (d.hub q true σ x wind slot Pr).limit z) :
    d.PositiveAt q .full E σ x wind slot Pr z value :=
  ⟨⟨_, (d.mark true q).test.nonempty.choose_spec⟩, _,
    fun _ => padicRound_ne_zero p _, scored, eq⟩

end
end SectionConjecture.LogBound.FullRows
