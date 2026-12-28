import SectionConjecture.Phase2.HighProjection.Limit
import SectionConjecture.Phase2.HighProjection.Rank

/-!
# The quotient construction

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lemma:projection`.
A state of the construction consists of quotient maps `π l` up to isogeny, parents `Y l` of the
projected points along a subsequence, and local fiber bounds `m l` with the strict inequality
`eq:projection-codimension`. A direction that violates exclusion infinitely often gives a new
state in which the quotients have smaller total rank.
-/

open SAV CategoryTheory AlgebraicGeometry Filter

namespace SectionConjecture.Phase2.HighProjection

open AV

noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {G : AbVar k}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (R : LieRep G V)

omit [CharZero k] in
/-- A closed set not contained in another closed set has a rational point outside it. -/
theorem exists_point_notMem {Z T : Set G.sch.left} (hZ : IsClosed Z) (hT : IsClosed T)
    (h : ¬ Z ⊆ T) : ∃ p : G.Point k, image p ∈ Z ∧ image p ∉ T := by
  by_contra hne
  refine h (closed_subset_of_points hZ hT fun p hp => ?_)
  by_contra hpT
  exact hne ⟨p, hp, hpT⟩

/-- **One factor of the quotient construction.** Let `D ⊆ Y` be the limit of violating
subvarieties for the image of `b`, and let `m` bound the local fibers of `Y` for the image of
`g`. The image of `D` under the quotient `ψ` by the image of `b` has a local fiber bound `m'`
for the image of `ψ g`. With `f` the generic fiber dimension of `ψ` on `D`, `f + m'` exceeds `m`
at most by the rank of `b` modulo `g`. -/
theorem exists_factor (h : RegularEnd G) (g b : endRing G) {D : Set G.sch.left}
    (hD : IsClosed D) (hDi : IsIrreducible D) :
    ∃ ψ : endRing G, LinearMap.ker (R.D ψ) = LinearMap.range (R.D b) ∧ ψ * b = 0 ∧
      ∃ (m' f : ℕ) (T : Set G.sch.left), IsClosed T ∧ ¬ D ⊆ T ∧
        (∀ (z : G.Point k) (m : ℕ), image z ∈ D →
          (∀ K ⊆ D, IsClosed K → IsIrreducible K → image z ∈ K →
            (∀ p, image p ∈ K → ∃ t, p - z = hom g t) → dimN K ≤ m) →
          f + m' + R.rk g ≤ m + R.rk (ψ * g) + R.rk b) ∧
        ∀ (Z : Set G.sch.left) (z : G.Point k), Z ⊆ D → IsClosed Z → IsIrreducible Z →
          image z ∈ Z → ¬ Z ⊆ T → (∀ p, image p ∈ Z → ∃ t, p - z = hom b t) →
          dimN Z ≤ f ∧ ∀ K ⊆ act (rep ψ) '' D, IsClosed K → IsIrreducible K →
            image (hom ψ z) ∈ K → (∀ p, image p ∈ K → ∃ t, p - hom ψ z = hom (ψ * g) t) →
              dimN K ≤ m' := by
  obtain ⟨ψ, x₁, N₁, hN₁, hψb, hψ⟩ := h.exists_quotient b
  obtain ⟨q, x₂, N₂, hN₂, hqg, hq⟩ := h.exists_quotient g
  obtain ⟨χ, x₃, N₃, hN₃, hχg, hχ⟩ := h.exists_quotient (ψ * g)
  have hYc : IsClosed (act (rep ψ) '' D) := act_isClosedMap (rep ψ) _ hD
  have hYi : IsIrreducible (act (rep ψ) '' D) := isIrreducible_act (rep ψ) hDi
  obtain ⟨f, hf, -, T₁, hT₁, hDT₁, hup₁⟩ := exists_fiber_dim (rep ψ) hD hDi
  obtain ⟨m', hm', -, T₂, hT₂, hDT₂, hup₂⟩ := exists_fiber_dim (rep χ) hYc hYi
  have hT₂' : IsClosed (act (rep ψ) ⁻¹' T₂) := hT₂.preimage (act (rep ψ)).continuous
  have hkill (x : endRing G) (y : endRing G) (hxy : x * y = 0) (t : G.Point k) :
      hom x (hom y t) = 0 := by
    rw [← hom_mul_apply, hxy, hom_zero, AddMonoidHom.zero_apply]
  refine ⟨ψ, ker_quotient R.D hN₁ hψb hψ, hψb, m', f, T₁ ∪ act (rep ψ) ⁻¹' T₂,
    hT₁.union hT₂', fun hsub => ?_, fun z m hz hm => ?_, fun Z z hZD hZ hZi hz hZT hZb => ?_⟩
  · rcases isPreirreducible_iff_isClosed_union_isClosed.mp hDi.2 _ _ hT₁ hT₂' hsub with h | h
    · exact hDT₁ h
    · exact hDT₂ (Set.image_subset_iff.mpr h)
  · have hrk := R.rk_quotient (ker_quotient R.D hN₁ hψb hψ) (ker_quotient R.D hN₂ hqg hq)
    have hbd := dimN_le_of_fiber hD hDi hz (rep q) ((rep χ).comp (rep ψ)) (rep b)
      (Nat.mul_pos hN₁ hN₃) (fun x hx => by
        have h1 := nsmul_eq_of_quotient hχ (p := hom ψ x) hx
        have h2 : hom ψ (N₃ • x - hom g (hom x₃ (hom ψ x))) = 0 := by
          rw [map_sub, map_nsmul, h1, hom_mul_apply, sub_self]
        have h3 := nsmul_eq_of_quotient hψ h2
        refine ⟨hom x₁ (N₃ • x - hom g (hom x₃ (hom ψ x))), ?_⟩
        rw [← h3, map_nsmul, map_sub, hkill q g hqg, sub_zero, map_nsmul, mul_smul])
      (n := m) fun K hK hKc hKi hzK hKq => hm K hK hKc hKi hzK <|
        sub_mem_range (rep g) hKc hKi hzK hN₂ fun p hp =>
          ⟨_, nsmul_eq_of_quotient hq (by rw [map_sub, hKq p hp, sub_self])⟩
    have h1 : dimN (act ((rep q).comp (rep b)) '' (Set.univ : Set G.sch.left)) =
        R.rk (q * b) := R.dimN_act_eq (q * b)
    rw [h1, act_comp (rep ψ) (rep χ) hD] at hbd
    omega
  · obtain ⟨p, hpZ, hpT⟩ := exists_point_notMem hZ (hT₁.union hT₂') hZT
    rw [Set.mem_union, not_or] at hpT
    have hconst (a : G.Point k) (ha : image a ∈ Z) : hom ψ a = hom ψ z := by
      obtain ⟨t, ht⟩ := hZb a ha
      rw [← sub_eq_zero, ← map_sub, ht, hkill ψ b hψb]
    refine ⟨hup₁ p (hZD hpZ) hpT.1 Z hZD hZ hZi hpZ fun a ha => ?_,
      fun K hK hKc hKi hzK hKg => ?_⟩
    · rw [hconst a ha, hconst p hpZ]
    · have hpT₂ : image (hom ψ z) ∉ T₂ := by
        rw [← hconst p hpZ, ← act_image (rep ψ)]
        exact hpT.2
      refine hup₂ _ (hK hzK) hpT₂ K hK hKc hKi hzK fun a ha => ?_
      obtain ⟨t, ht⟩ := hKg a ha
      rw [← sub_eq_zero, ← map_sub, ht, hkill χ _ hχg]

variable {ι : Type*} [Fintype ι]

/-- The image of the limiting projector in the product of the projected factors. -/
def space (e : ι → endRing G) (P : Module.End ℂ V) (π : ι → endRing G) :
    Submodule ℂ (ι → V) :=
  LinearMap.range (LinearMap.pi fun l => R.D (π l * e l) ∘ₗ P)

/-- A state of the quotient construction. -/
structure State (e : ι → endRing G) (P : Module.End ℂ V) (y : ℕ → ι → G.Point k) where
  /-- The quotient maps, up to isogeny. -/
  π : ι → endRing G
  /-- The parents. -/
  Y : ι → Set G.sch.left
  /-- The local fiber bounds. -/
  m : ι → ℕ
  /-- The subsequence. -/
  u : ℕ → ℕ
  strictMono : StrictMono u
  isClosed : ∀ l, IsClosed (Y l)
  isIrreducible : ∀ l, IsIrreducible (Y l)
  mem : ∀ i l, image (hom (π l) (y (u i) l)) ∈ Y l
  lift : ∀ l p, image p ∈ Y l → ∃ a, hom (π l) a = p
  fib : ∀ᶠ i in atTop, ∀ l, ∀ K ⊆ Y l, IsClosed K → IsIrreducible K →
    image (hom (π l) (y (u i) l)) ∈ K →
    (∀ p, image p ∈ K → ∃ t, p - hom (π l) (y (u i) l) = hom (π l * e l) t) → dimN K ≤ m l
  codim : ∑ l, m l + Module.finrank ℂ (space R e P π) < ∑ l, R.rk (π l * e l)

variable {R} {e : ι → endRing G} {P : Module.End ℂ V} {y : ℕ → ι → G.Point k}

/-- A violation of exclusion at the index `i` for the images of the endomorphisms `B l`. -/
def State.Violates (σ : State R e P y) (B : ι → endRing G) (i : ℕ) (Z : ι → Set G.sch.left) :
    Prop :=
  (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (hom (σ.π l) (y (σ.u i) l)) ∈ Z l ∧
    Z l ⊆ σ.Y l ∧ ∀ p, image p ∈ Z l → ∃ t, p - hom (σ.π l) (y (σ.u i) l) = hom (B l) t) ∧
  ∑ l, R.rk (B l) ≤ ∑ l, dimN (Z l) + Module.finrank ℂ
    (space R e P σ.π ⊓ Submodule.pi Set.univ fun l => LinearMap.range (R.D (B l)) :
      Submodule ℂ (ι → V))

omit [CharZero k] [IsAlgClosed k] in
/-- The numerical part of the step (`eq:projection-codimension`). -/
theorem finrank_space_quotient (e : ι → endRing G) (P : Module.End ℂ V) (π ψ B : ι → endRing G)
    (h : ∀ l, LinearMap.ker (R.D (ψ l)) = LinearMap.range (R.D (B l))) :
    Module.finrank ℂ (space R e P fun l => ψ l * π l) + Module.finrank ℂ
      (space R e P π ⊓ Submodule.pi Set.univ fun l => LinearMap.range (R.D (B l)) :
        Submodule ℂ (ι → V)) = Module.finrank ℂ (space R e P π) := by
  have hmap : (space R e P π).map (piEnd fun l => R.D (ψ l)) =
      space R e P fun l => ψ l * π l := by
    unfold space
    rw [← LinearMap.range_comp]
    congr 1
    ext v l
    simp [piEnd, mul_assoc]
  have := finrank_map_piEnd (fun l => R.D (ψ l)) (fun l => R.D (B l)) h (space R e P π)
  rwa [hmap] at this

/-- **The quotient step.** A direction that violates exclusion infinitely often gives a new
state whose quotient maps factor through the quotient by that direction. -/
theorem State.exists_step (h : RegularEnd G) (σ : State R e P y) (B : ι → endRing G)
    (hB : ∃ᶠ i in atTop, ∃ Z, σ.Violates B i Z) :
    ∃ (σ' : State R e P y) (ψ : ι → endRing G), (∀ l, σ'.π l = ψ l * σ.π l) ∧
      ∀ l, LinearMap.ker (R.D (ψ l)) = LinearMap.range (R.D (B l)) ∧ ψ l * B l = 0 := by
  classical
  have := AV.noetherian G
  obtain ⟨v, hv, hvP⟩ := extraction_of_frequently_atTop (hB.and_eventually σ.fib)
  choose Z₀ hZ₀ using fun i => (hvP i).1
  have hfib₀ := fun i => (hvP i).2
  obtain ⟨w, D, hw, hDall⟩ := exists_limits Z₀ fun i l => ((hZ₀ i).1 l).2.1
  -- Replace the sequence by the subsequence.
  let z (i : ℕ) (l : ι) : G.Point k := hom (σ.π l) (y (σ.u (v (w i))) l)
  let Z (i : ℕ) (l : ι) : Set G.sch.left := Z₀ (w i) l
  have hZ (i l) : IsClosed (Z i l) ∧ IsIrreducible (Z i l) ∧ image (z i l) ∈ Z i l ∧
      Z i l ⊆ σ.Y l ∧ ∀ p, image p ∈ Z i l → ∃ t, p - z i l = hom (B l) t := (hZ₀ (w i)).1 l
  have hZs (i) := (hZ₀ (w i)).2
  have hfib (i l) : ∀ K ⊆ σ.Y l, IsClosed K → IsIrreducible K → image (z i l) ∈ K →
      (∀ p, image p ∈ K → ∃ t, p - z i l = hom (σ.π l * e l) t) → dimN K ≤ σ.m l :=
    hfib₀ (w i) l
  have hD (l) : IsClosed (D l) := (hDall l).1
  have hDi (l) : IsIrreducible (D l) := (hDall l).2.1
  have hZD (i l) : Z i l ⊆ D l := (hDall l).2.2.1 i
  have hgen (l) (T : Set G.sch.left) (hT : IsClosed T) (hDT : ¬ D l ⊆ T) :
      ∀ᶠ i in atTop, ¬ Z i l ⊆ T := (hDall l).2.2.2 T hT hDT
  have hDY (l) : D l ⊆ σ.Y l := by
    by_contra hne
    obtain ⟨i, hi⟩ := (hgen l _ (σ.isClosed l) hne).exists
    exact hi (hZ i l).2.2.2.1
  choose ψ hψker hψB m' f T hT hDT hnum hloc using fun l =>
    exists_factor R h (σ.π l * e l) (B l) (hD l) (hDi l)
  have hev : ∀ᶠ i in atTop, ∀ l, ¬ Z i l ⊆ T l :=
    eventually_all.mpr fun l => hgen l _ (hT l) (hDT l)
  refine ⟨{
    π := fun l => ψ l * σ.π l
    Y := fun l => act (rep (ψ l)) '' D l
    m := m'
    u := σ.u ∘ v ∘ w
    strictMono := σ.strictMono.comp (hv.comp hw)
    isClosed := fun l => act_isClosedMap _ _ (hD l)
    isIrreducible := fun l => isIrreducible_act _ (hDi l)
    mem := fun i l => (mem_act _ (hD l)).mpr ⟨z i l, hZD i l (hZ i l).2.2.1, rfl⟩
    lift := fun l p hp => ?_
    fib := ?_
    codim := ?_ }, ψ, fun _ => rfl, fun l => ⟨hψker l, hψB l⟩⟩
  · obtain ⟨a, ha, rfl⟩ := (mem_act _ (hD l)).mp hp
    obtain ⟨b, rfl⟩ := σ.lift l a (hDY l ha)
    exact ⟨b, rfl⟩
  · filter_upwards [hev] with i hi l K hK hKc hKi hzK hKg
    refine (hloc l (Z i l) (z i l) (hZD i l) (hZ i l).1 (hZ i l).2.1 (hZ i l).2.2.1 (hi l)
      (hZ i l).2.2.2.2).2 K hK hKc hKi hzK fun p hp => ?_
    obtain ⟨t, ht⟩ := hKg p hp
    exact ⟨t, by rw [← mul_assoc]; exact ht⟩
  · obtain ⟨i, hi⟩ := hev.exists
    have h1 (l) := hnum l (z i l) (σ.m l) (hZD i l (hZ i l).2.2.1)
      fun K hK => hfib i l K (hK.trans (hDY l))
    have h2 (l) := (hloc l (Z i l) (z i l) (hZD i l) (hZ i l).1 (hZ i l).2.1 (hZ i l).2.2.1
      (hi l) (hZ i l).2.2.2.2).1
    have h3 := finrank_space_quotient (R := R) e P σ.π ψ B hψker
    have h4 := σ.codim
    have h5 : ∑ l, R.rk (B l) ≤ ∑ l, dimN (Z i l) + _ := hZs i
    have h6 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h1 l
    have h7 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h2 l
    simp only [Finset.sum_add_distrib] at h6
    simp only [mul_assoc]
    omega

/-- A violating direction that loses no rank is trivial. -/
theorem State.eq_zero_of_violates (h : RegularEnd G) (σ : State R e P y) (B ψ : ι → endRing G)
    (hψ : ∀ l, LinearMap.ker (R.D (ψ l)) = LinearMap.range (R.D (B l)) ∧ ψ l * B l = 0)
    (hrk : ∀ l, R.rk (ψ l * σ.π l) = R.rk (σ.π l)) {i : ℕ} {Z : ι → Set G.sch.left}
    (hZ : σ.Violates B i Z) (l : ι) : B l = 0 := by
  have hbot (l) : LinearMap.range (R.D (σ.π l)) ⊓ LinearMap.ker (R.D (ψ l)) = ⊥ := by
    have := R.rk_mul_add (ψ l) (σ.π l)
    exact Submodule.finrank_eq_zero.mp (by have := hrk l; omega)
  have h0 (l) : dimN (Z l) = 0 := by
    obtain ⟨x, N, hN, hx⟩ := R.exists_left_inverse h (hbot l)
    obtain ⟨hc, hi, hz, hY, hB⟩ := hZ.1 l
    refine dimN_eq_zero hc hi hz hN fun p hp => ?_
    obtain ⟨a, ha⟩ := σ.lift l p (hY hp)
    obtain ⟨t, ht⟩ := hB p hp
    have h1 : hom (σ.π l) (a - y (σ.u i) l) = hom (B l) t := by rw [map_sub, ha, ht]
    have h2 : N • hom (B l) t = hom (σ.π l * x) (hom (ψ l * B l) t) := by
      rw [← h1, ← hom_nsmul_one, ← hom_mul_apply, ← hx, hom_mul_apply, hom_mul_apply (ψ l), h1]
      rfl
    rw [ht, h2, (hψ l).2, hom_zero, AddMonoidHom.zero_apply, map_zero]
  have hbot' : (space R e P σ.π ⊓ Submodule.pi Set.univ fun l => LinearMap.range (R.D (B l)) :
      Submodule ℂ (ι → V)) = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr ?_
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    funext l
    refine (Submodule.mem_bot ℂ).mp (hbot l ▸ ⟨⟨R.D (e l) (P v), ?_⟩, ?_⟩)
    · simp
    · rw [(hψ l).1]
      exact hv l (Set.mem_univ l)
  have h1 := hZ.2
  rw [hbot', finrank_bot, Finset.sum_congr rfl fun l _ => h0 l, Finset.sum_const_zero,
    zero_add] at h1
  exact R.eq_zero_of_rk
    (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp h1) l (Finset.mem_univ l))

/-- **Exclusion after finitely many quotients.** From any state one reaches a state in which no
nonzero direction violates exclusion infinitely often. -/
theorem State.exists_excluded (h : RegularEnd G) (σ : State R e P y) :
    ∃ σ' : State R e P y, ∀ B : ι → endRing G, (∃ l, B l ≠ 0) →
      ∀ᶠ i in atTop, ∀ Z, ¬ σ'.Violates B i Z := by
  induction hr : ∑ l, R.rk (σ.π l) using Nat.strong_induction_on generalizing σ with
  | _ r ih =>
    by_contra hne
    push Not at hne
    obtain ⟨B, ⟨l₀, hl₀⟩, hB⟩ := hne σ
    obtain ⟨σ', ψ, hπ, hψ⟩ := σ.exists_step h B hB
    have hle (l) : R.rk (σ'.π l) ≤ R.rk (σ.π l) := by
      rw [hπ]
      exact R.rk_mul_le _ _
    by_cases heq : ∀ l, R.rk (σ'.π l) = R.rk (σ.π l)
    · obtain ⟨i, Z, hZ⟩ := hB.exists
      exact hl₀ (σ.eq_zero_of_violates h B ψ hψ (fun l => by rw [← hπ, heq]) hZ l₀)
    · obtain ⟨l, hl⟩ := not_forall.mp heq
      have hlt : ∑ l, R.rk (σ'.π l) < r := by
        rw [← hr]
        exact Finset.sum_lt_sum (fun l _ => hle l) ⟨l, Finset.mem_univ l, lt_of_le_of_ne (hle l) hl⟩
      obtain ⟨σ'', h''⟩ := ih _ hlt σ' rfl
      obtain ⟨B', hB', hB''⟩ := hne σ''
      exact hB'' ((h'' B' hB').mono fun i hi => not_exists.mpr hi)

end

end SectionConjecture.Phase2.HighProjection
