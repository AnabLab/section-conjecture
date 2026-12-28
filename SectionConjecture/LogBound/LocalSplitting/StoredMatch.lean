import SectionConjecture.LogBound.LocalSplitting.Identities
import SectionConjecture.LogBound.LocalSplitting.TwoCentres
import SectionConjecture.LogBound.FullRows.PointRows

/-!
# Comparing the stored moving point gates at the receiver

Proof-InternalSpecialization §1 and trchoice §23.1. The two point rows
can use distinct coefficient fields. Compare their descended units at
the actual receiver tuples after matching the markings, with the same
seed and the same realization of its phases.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.LocalSplitting

open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds VolumeComparison Puiseux MarkedCharts
open MovingGates Specialize FullRows FourierGates
open PadicSchanuel.LocalWeights

open TateSeeds

/-- Convergence of both entries of a descended unit at the receiver
gives convergence over the original coefficient field. -/
theorem absolute_of_point {p : ℕ} [Fact p.Prime] {J K P : Type}
    [Field K] [NumberField K] [Fintype J] [Fintype P] [DecidableEq P]
    {e : J → ℕ+} {φ : K →+* qbar} {t : GrowthBudget K e} {G : Air J qbar P}
    (ht : Stored φ t G) (σ : qbar →+* ℂ_[p]) (y : J → ℂ_[p])
    (k₁ : AbsoluteM (σ.comp φ) y (downU φ G).val)
    (k₂ : AbsoluteM (σ.comp φ) y (downU φ G).inv) :
    AbsoluteM σ y G.val ∧ AbsoluteM σ y G.inv := by
  rw [← ht.upU_downU]
  exact ⟨(absoluteM_up φ σ y (downU φ G).val).mpr k₁,
    (absoluteM_up φ σ y (downU φ G).inv).mpr k₂⟩

variable [HasFullValueGroup] {p : ℕ} [Fact p.Prime] {n d : ℕ} [NeZero n] [NeZero d]
  {V : Type} [Fintype V] [DecidableEq V] {S : Bottom} {M : MarkedChart S} {L : Type} [Fintype L]
  [DecidableEq L] (ρ : M.G → Equiv.Perm L) (D m : ℕ) {q : ℕ} (shear : Fin (q + 1) → Equiv.Perm L)
  {A B J J' K K' LS H P R : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype J] [DecidableEq J] [Fintype J'] [DecidableEq J'] [Field K] [Field K']
  [NumberField K] [NumberField K']
  [Fintype LS] [DecidableEq LS] [Fintype H] [DecidableEq H] [Fintype P] [DecidableEq P]
  [Fintype R] [DecidableEq R]

/-- At a matched pair of markings the units of the two stored point
rows agree. This first case uses one initial marking family `γ`
with compatible substitutions. The seed, ports and permutation are shared.
Convergence is taken at the descended gates, as in `Leaves.unit`.
The result applies at every good window and letter of `matched_reindex`. -/
theorem frozenUnit_moving_split (E : LocalPriceExtension p) (σ : qbar →+* ℂ_[p]) {ω : ℂ_[p]}
    (hω : IsPrimitiveRoot ω n) (U : Coords S) (ρS : M.G → Equiv.Perm LS) (DS mS : ℕ)
    (r : Route S LS) (γS : r.Markings M U) (hγS : ∀ i y, (γS i).1 y ∈ (fibre U).Rooted)
    (eM : Pump.Hub n d ((L × Bool × Fin D) × (LS × Bool × Fin DS)) × H ≃ P)
    (τ : Equiv.Perm P) (rel : R ≃ P) {js jc : J} (hj : js ≠ jc) (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) {js' jc' : J'} (hj' : js' ≠ jc') (φ' : K' →+* qbar) {ζ' : K'}
    (h' : IsPrimitiveRoot ζ' d) (hζ : σ (φ ζ) = σ (φ' ζ')) (s : Subst V (A ⊕ B) qbar)
    (s' : Subst V B qbar) (hm : s.moved = s'.moved)
    (hι : ∀ v, v ∉ s.moved → s.ι v = .inr (s'.ι v)) {a : A → ℂ_[p]}
    (hspec : ∀ v ∈ s.moved, spec σ a (s.U v) = up σ (s'.U v))
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ i f ∈ s'.Rooted) {ψM : A ⊕ B ↪ J} {ψM' : B ↪ J'} {y : J → ℂ_[p]}
    {y' : J' → ℂ_[p]} (ha : ∀ x, y (ψM (.inl x)) = a x)
    (hb : ∀ i, y (ψM (.inr i)) = y' (ψM' i)) (hsA : ∀ x, ψM (.inl x) ≠ js)
    (hcA : ∀ x, ψM (.inl x) ≠ jc) (hs : ∀ i, ψM (.inr i) = js ↔ ψM' i = js')
    (hc : ∀ i, ψM (.inr i) = jc ↔ ψM' i = jc') (hconv : ∀ i f, RunConv s σ (y ∘ ψM) (γ i f))
    (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψM') (γ i f))
    {ψS : Unit ↪ J} {ψS' : Unit ↪ J'} (hyS : y ∘ ψS = y' ∘ ψS') (hsS : ∀ i, ψS i = js ↔ ψS' i = js')
    (hcS : ∀ i, ψS i = jc ↔ ψS' i = jc') (hS : AbsoluteM σ (y ∘ ψS) (seedGate ρS DS mS r γS hγS).val)
    {e : J → ℕ+} {e' : J' → ℕ+} {t : GrowthBudget K e} {t' : GrowthBudget K' e'} :
    let x := PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ
    let x' := PointLeaf.moving n d s' ρ D m shear γ hγ' U ρS DS mS r γS hγS ψM' ψS' eM τ
    Stored φ t (x.gate js jc n d φ h) →
    Stored φ' t' (x'.gate js' jc' n d φ' h') →
    let G := x.point js jc n d φ h
    let G' := x'.point js' jc' n d φ' h'
    ∀ (k₁ : AbsoluteM (σ.comp φ) y G.val) (k₂ : AbsoluteM (σ.comp φ) y G.inv)
      (k₁' : AbsoluteM (σ.comp φ') y' G'.val) (k₂' : AbsoluteM (σ.comp φ') y' G'.inv),
      frozenUnit E (σ.comp φ) y rel G k₁ k₂ =
        frozenUnit E (σ.comp φ') y' rel G' k₁' k₂' := by
  intro x x' ht ht' G G' k₁ k₂ k₁' k₂'
  obtain ⟨a₁, a₂⟩ := absolute_of_point ht σ y k₁ k₂
  obtain ⟨a₁', a₂'⟩ := absolute_of_point ht' σ y' k₁' k₂'
  refine (frozenUnit_downU E φ σ y rel ht.upU_downU k₁ k₂ a₁ a₂).trans ?_
  refine Eq.trans ?_ (frozenUnit_downU E φ' σ y' rel ht'.upU_downU k₁' k₂' a₁' a₂').symm
  exact frozenUnit_split ρ D m shear E σ hω eM τ rel hj φ h hj' φ' h' hζ
    s s' hm hι hspec hγ hγ' ha hb hsA hcA hs hc hconv hconv' hyS hsS hcS hS
    (gS := seedGate ρS DS mS r γS hγS) rfl rfl a₁ a₂ a₁' a₂'

variable {V' : Type} [Fintype V'] [DecidableEq V']

/-- **Two centres.** The moving families may even live on different
chart variables. Match the arc and common markings by the equality
of specialized series from `exists_remark_spec_eq`, before choosing
any common tuple. This gives the same evaluated units on the two
descended point gates for every permitted tuple and relabelling. -/
theorem frozenUnit_moving_spec (E : LocalPriceExtension p) (σ : qbar →+* ℂ_[p]) {ω : ℂ_[p]}
    (hω : IsPrimitiveRoot ω n) (U : Coords S) (ρS : M.G → Equiv.Perm LS) (DS mS : ℕ)
    (r : Route S LS) (γS : r.Markings M U) (hγS : ∀ i y, (γS i).1 y ∈ (fibre U).Rooted)
    (eM : Pump.Hub n d ((L × Bool × Fin D) × (LS × Bool × Fin DS)) × H ≃ P)
    (τ : Equiv.Perm P) (rel : R ≃ P) {js jc : J} (hj : js ≠ jc) (φ : K →+* qbar) {ζ : K}
    (h : IsPrimitiveRoot ζ d) {js' jc' : J'} (hj' : js' ≠ jc') (φ' : K' →+* qbar) {ζ' : K'}
    (h' : IsPrimitiveRoot ζ' d) (hζ : σ (φ ζ) = σ (φ' ζ')) (s : Subst V (A ⊕ B) qbar)
    (s' : Subst V' B qbar) {a : A → ℂ_[p]}
    {γ : Fin (q + 1) → (M.F.A →+* Puiseux V qbar)}
    {γ' : Fin (q + 1) → (M.F.A →+* Puiseux V' qbar)} (hγ : ∀ i f, γ i f ∈ s.Rooted)
    (hγ' : ∀ i f, γ' i f ∈ s'.Rooted)
    (hspec : ∀ i f, spec σ a (substMarking s (γ i) (hγ i) f) =
      up σ (substMarking s' (γ' i) (hγ' i) f))
    {ψM : A ⊕ B ↪ J} {ψM' : B ↪ J'} {y : J → ℂ_[p]}
    {y' : J' → ℂ_[p]} (ha : ∀ x, y (ψM (.inl x)) = a x)
    (hb : ∀ i, y (ψM (.inr i)) = y' (ψM' i)) (hsA : ∀ x, ψM (.inl x) ≠ js)
    (hcA : ∀ x, ψM (.inl x) ≠ jc) (hs : ∀ i, ψM (.inr i) = js ↔ ψM' i = js')
    (hc : ∀ i, ψM (.inr i) = jc ↔ ψM' i = jc') (hconv : ∀ i f, RunConv s σ (y ∘ ψM) (γ i f))
    (hconv' : ∀ i f, RunConv s' σ (y' ∘ ψM') (γ' i f))
    {ψS : Unit ↪ J} {ψS' : Unit ↪ J'} (hyS : y ∘ ψS = y' ∘ ψS') (hsS : ∀ i, ψS i = js ↔ ψS' i = js')
    (hcS : ∀ i, ψS i = jc ↔ ψS' i = jc') (hS : AbsoluteM σ (y ∘ ψS) (seedGate ρS DS mS r γS hγS).val)
    {e : J → ℕ+} {e' : J' → ℕ+} {t : GrowthBudget K e} {t' : GrowthBudget K' e'} :
    let x := PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ
    let x' := PointLeaf.moving n d s' ρ D m shear γ' hγ' U ρS DS mS r γS hγS ψM' ψS' eM τ
    Stored φ t (x.gate js jc n d φ h) →
    Stored φ' t' (x'.gate js' jc' n d φ' h') →
    let G := x.point js jc n d φ h
    let G' := x'.point js' jc' n d φ' h'
    ∀ (k₁ : AbsoluteM (σ.comp φ) y G.val) (k₂ : AbsoluteM (σ.comp φ) y G.inv)
      (k₁' : AbsoluteM (σ.comp φ') y' G'.val) (k₂' : AbsoluteM (σ.comp φ') y' G'.inv),
      frozenUnit E (σ.comp φ) y rel G k₁ k₂ =
        frozenUnit E (σ.comp φ') y' rel G' k₁' k₂' := by
  intro x x' ht ht' G G' k₁ k₂ k₁' k₂'
  obtain ⟨a₁, a₂⟩ := absolute_of_point ht σ y k₁ k₂
  obtain ⟨a₁', a₂'⟩ := absolute_of_point ht' σ y' k₁' k₂'
  refine (frozenUnit_downU E φ σ y rel ht.upU_downU k₁ k₂ a₁ a₂).trans ?_
  refine Eq.trans ?_ (frozenUnit_downU E φ' σ y' rel ht'.upU_downU k₁' k₂' a₁' a₂').symm
  have hn1 : ‖ω‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne n) hω.pow_eq_one
  have hd1 : ‖σ (φ ζ)‖ = 1 := FourierPump.norm_eq_one_of_pow_eq_one (NeZero.ne d)
    (by rw [← map_pow, ← map_pow, h.pow_eq_one, map_one, map_one])
  let gS := seedGate ρS DS mS r γS hγS
  have hS' : AbsoluteM σ (y' ∘ ψS') gS.val := hyS ▸ hS
  exact leafGate_matched E σ hω eM τ rel hj φ h
    (absoluteM_gate_subst σ ρ D m shear s hγ hconv) hS hj' φ' h'
    (absoluteM_gate_subst σ ρ D m shear s' hγ' hconv') hS'
    (fun u b => evalM_phase_gate_spec_eq σ a ρ D m shear s s' hγ hγ' hspec js jc js' jc' n d
      hn1 hd1 hζ ha hb hsA hcA hs hc hconv hconv' u b)
    (fun u b => evalM_phase_seed_eq σ gS js jc js' jc' n d hζ hyS hsS hcS u b) a₁ a₂ a₁' a₂'

end SectionConjecture.LogBound.LocalSplitting
