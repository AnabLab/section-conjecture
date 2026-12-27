import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.GeometricDetection.FormalTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Doubt 2: changing the adapted frame on one arc

Part of #2721 (oai-miner's review, comment 8107064145, section 2; the test oai-miner set after
#3677). A formal transport `W` along an arc has the formal arc flag `W.F = framed (W.P * W.G) W.e`
(OAI `FormalTransport.lean`), where `W.G` is the frame and `W.P` the transport, which depends
only on the connection `W.ω`. The frame of the Hodge estimate is chosen per mark (its gauge), so
two gauges give two formal transports along the same arc.

`arcFlag_eq_of_adapted`: if both connections specialize to the same analytic connection and both
frames specialize to frames which give the same filtered flag wherever both are units (which
`PeriodVariation.Adapts` gives for two adapted gauges: both push the standard flag to `V.Fd`),
then the two formal arc flags are equal, possibly with different labels. The hypotheses have the
shape of `ArcInput.strings` (`FormalSpecialization`), with `σ = S.twist p` and
`Z = {z | straight y a z}`, assumed infinite.

The proof transfers the two transition identities `(adj G₂ · G₁) j i = 0` for `e₂ j < e₁ i` (and
symmetrically), which hold pointwise by `push_eq_iff`, to the formal frames: a rational series
whose specialization vanishes on infinitely many points of the arc is zero (`RationalSpec`), and
the frames are units off finitely many points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory

open _root_.OAI.AlgebraicGeometry.ZilberPink FlagGeneration GeometricDetection
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems FormalFlags
open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation (push std Maps mem_std)
open Matrix PowerSeries
open scoped LaurentSeries

variable {K C : Type} [Field K] [Field C] {n : Type} [Fintype n]

namespace RationalSpec

variable {Y : Type} {σ : K →+* C} {z : Y → C}

/-- Zero specializes to zero. -/
theorem zero : RationalSpecialization σ z (0 : K⟦X⟧) (0 : Y → C) :=
  ⟨0, 1, by simp, by simp, fun y => by simp⟩

/-- One specializes to one. -/
theorem one : RationalSpecialization σ z (1 : K⟦X⟧) (1 : Y → C) :=
  ⟨1, 1, by simp, by simp, fun y => by simp⟩

/-- Sums of specializing series. -/
theorem add {f g : K⟦X⟧} {b c : Y → C} (hf : RationalSpecialization σ z f b)
    (hg : RationalSpecialization σ z g c) : RationalSpecialization σ z (f + g) (b + c) := by
  obtain ⟨p, q, q0, hq, hy⟩ := hf
  obtain ⟨p', q', q0', hq', hy'⟩ := hg
  refine ⟨p * q' + p' * q, q * q', by simp [q0, q0'], ?_, fun y => ?_⟩
  · push_cast
    rw [← hq, ← hq']
    ring
  · obtain ⟨a, e⟩ := hy y
    obtain ⟨a', e'⟩ := hy' y
    refine ⟨by simp [a, a'], ?_⟩
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Pi.add_apply]
    rw [← e, ← e']
    ring

/-- Products of specializing series. -/
theorem mul {f g : K⟦X⟧} {b c : Y → C} (hf : RationalSpecialization σ z f b)
    (hg : RationalSpecialization σ z g c) : RationalSpecialization σ z (f * g) (b * c) := by
  obtain ⟨p, q, q0, hq, hy⟩ := hf
  obtain ⟨p', q', q0', hq', hy'⟩ := hg
  refine ⟨p * p', q * q', by simp [q0, q0'], ?_, fun y => ?_⟩
  · push_cast
    rw [← hq, ← hq']
    ring
  · obtain ⟨a, e⟩ := hy y
    obtain ⟨a', e'⟩ := hy' y
    refine ⟨by simp [a, a'], ?_⟩
    simp only [Polynomial.eval₂_mul, Pi.mul_apply]
    rw [← e, ← e']
    ring

/-- Negatives of specializing series. -/
theorem neg {f : K⟦X⟧} {b : Y → C} (hf : RationalSpecialization σ z f b) :
    RationalSpecialization σ z (-f) (-b) := by
  obtain ⟨p, q, q0, hq, hy⟩ := hf
  refine ⟨-p, q, q0, ?_, fun y => ⟨(hy y).1, ?_⟩⟩
  · rw [mul_neg, hq]
    push_cast
    rfl
  · simp only [Polynomial.eval₂_neg, Pi.neg_apply, mul_neg, (hy y).2]

/-- Differences of specializing series. -/
theorem sub {f g : K⟦X⟧} {b c : Y → C} (hf : RationalSpecialization σ z f b)
    (hg : RationalSpecialization σ z g c) : RationalSpecialization σ z (f - g) (b - c) := by
  simpa [sub_eq_add_neg] using add hf (neg hg)

/-- Finite sums. -/
theorem sum {ι : Type} (s : Finset ι) {f : ι → K⟦X⟧} {b : ι → Y → C}
    (h : ∀ i ∈ s, RationalSpecialization σ z (f i) (b i)) :
    RationalSpecialization σ z (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Finite products. -/
theorem prod {ι : Type} (s : Finset ι) {f : ι → K⟦X⟧} {b : ι → Y → C}
    (h : ∀ i ∈ s, RationalSpecialization σ z (f i) (b i)) :
    RationalSpecialization σ z (∏ i ∈ s, f i) (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty]
    exact one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Determinants of matrices with specializing entries. -/
theorem det [DecidableEq n] {M : Matrix n n K⟦X⟧} {N : Y → Matrix n n C}
    (h : ∀ i j, RationalSpecialization σ z (M i j) (fun y => N y i j)) :
    RationalSpecialization σ z M.det (fun y => (N y).det) := by
  have e : (fun y => (N y).det) =
      ∑ τ : Equiv.Perm n, Equiv.Perm.sign τ • ∏ i, fun y => N y (τ i) i := by
    funext y
    simp [Matrix.det_apply, Finset.sum_apply, Finset.prod_apply]
  rw [Matrix.det_apply, e]
  refine sum _ fun τ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs
  · rw [hs, one_smul, one_smul]
    exact prod _ fun i _ => h (τ i) i
  · rw [hs, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
    exact neg (prod _ fun i _ => h (τ i) i)

/-- Entries of the adjugate. -/
theorem adjugate [DecidableEq n] {M : Matrix n n K⟦X⟧} {N : Y → Matrix n n C}
    (h : ∀ i j, RationalSpecialization σ z (M i j) (fun y => N y i j)) (i j : n) :
    RationalSpecialization σ z (M.adjugate i j) (fun y => (N y).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  refine det fun k l => ?_
  by_cases hk : k = j
  · subst hk
    by_cases hl : l = i
    · subst hl
      simp only [Matrix.updateRow_self, Pi.single_eq_same]
      exact one
    · simp only [Matrix.updateRow_self, Pi.single_apply, hl, ite_false]
      exact zero
  · simp only [Matrix.updateRow_ne hk]
    exact h k l

/-- Entries of products. -/
theorem mulEntry {A B : Matrix n n K⟦X⟧} {N N' : Y → Matrix n n C}
    (hA : ∀ i j, RationalSpecialization σ z (A i j) (fun y => N y i j))
    (hB : ∀ i j, RationalSpecialization σ z (B i j) (fun y => N' y i j)) (i j : n) :
    RationalSpecialization σ z ((A * B) i j) (fun y => (N y * N' y) i j) := by
  have e : (fun y => (N y * N' y) i j) = ∑ k, (fun y => N y i k) * (fun y => N' y k j) := by
    funext y
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [Matrix.mul_apply, e]
  exact sum _ fun k _ => mul (hA i k) (hB k j)

/-- A specializing series whose specialization vanishes on an infinite part of the arc is zero. -/
theorem eq_zero_of_infinite {σ : K →+* C} {Z : Set C} {f : K⟦X⟧} {b : C → C}
    (h : SpecializesOn σ Z f b) {Z' : Set C} (hZ' : Z' ⊆ Z) (inf : Z'.Infinite)
    (hb : ∀ y ∈ Z', b y = 0) : f = 0 := by
  obtain ⟨p, q, q0, hq, hy⟩ := h
  have hp : p.map σ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun y hy' => ?_) inf
    have e := (hy ⟨y, hZ' hy'⟩).2
    simp only [hb y hy', mul_zero] at e
    show Polynomial.IsRoot _ _
    simp only [Polynomial.IsRoot, Polynomial.eval_map]
    exact e.symm
  have hp0 : p = 0 := (Polynomial.map_eq_zero σ).mp hp
  rw [hp0, Polynomial.coe_zero] at hq
  have hq0 : (q : K⟦X⟧) ≠ 0 := by
    rw [Ne, Polynomial.coe_eq_zero_iff]
    rintro rfl
    simp at q0
  exact (mul_eq_zero.mp hq).resolve_left hq0

/-- A nonzero specializing series has finitely many zeros on the arc. -/
theorem finite_zeros {σ : K →+* C} {Z : Set C} {f : K⟦X⟧} {b : C → C}
    (h : SpecializesOn σ Z f b) (hf : f ≠ 0) : {y ∈ Z | b y = 0}.Finite := by
  by_contra hinf
  exact hf (eq_zero_of_infinite h (fun y hy => hy.1) hinf fun y hy => hy.2)

end RationalSpec

/-- A matrix maps the coordinate flag of `d` into that of `d'` when its entries vanish below the
diagonal of the degrees. -/
theorem maps_std {R : Type} [Field R] {d d' : n → ℤ} {A : Matrix n n R}
    (h : ∀ i j, d' j < d i → A j i = 0) : Maps (std d) (std d') A := by
  intro p x hx
  rw [mem_std] at hx ⊢
  intro j hj
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : d i < p
  · rw [hx i hi, mul_zero]
  · rw [h i j (lt_of_lt_of_le hj (not_lt.mp hi)), zero_mul]

/-- A matrix maps the coordinate flag of `d` into that of `d'` only if its entries vanish below
the diagonal of the degrees. -/
theorem entry_of_maps_std {R : Type} [Field R] [DecidableEq n] {d d' : n → ℤ} {A : Matrix n n R}
    (h : Maps (std d) (std d') A) (i j : n) (hij : d' j < d i) : A j i = 0 := by
  have hx : Pi.single i (1 : R) ∈ std d (d i) := by
    rw [mem_std]
    intro k hk
    rw [Pi.single_eq_of_ne]
    rintro rfl
    exact lt_irrefl _ hk
  have := (mem_std.mp (h hx)) j hij
  simpa [Matrix.mulVec_single] using this

open _root_.OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
  (push_le push_mul push_left push_gc)

/-- Two frames giving the same filtered flag: the transition entries vanish below the diagonal of
the degrees, in the form `(adj V * U) j i = 0`. -/
theorem adjugate_entry_of_push_eq {R : Type} [Field R] [DecidableEq n] {U V : Matrix n n R}
    (hV : IsUnit V) {d d' : n → ℤ} (h : push U (std d) = push V (std d')) (i j : n)
    (hij : d' j < d i) : (V.adjugate * U) j i = 0 := by
  have hA : push (V⁻¹ * U) (std d) ≤ std d' := by
    rw [push_mul, h, push_left hV]
  have e := entry_of_maps_std (push_le.mp hA) i j hij
  have hU : U = V * (V⁻¹ * U) := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
  rw [hU, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_apply, e, smul_zero]

/-- Vanishing transition entries give an inclusion of the framed flags. -/
theorem push_le_of_adjugate_entry {R : Type} [Field R] [DecidableEq n] {U V : Matrix n n R}
    (hV : IsUnit V) {d d' : n → ℤ} (h : ∀ i j, d' j < d i → (V.adjugate * U) j i = 0) :
    push U (std d) ≤ push V (std d') := by
  have hU : U = V * (V⁻¹ * U) := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det V).mp hV)]
  rw [hU, push_mul]
  refine (push_gc V).monotone_l (push_le.mpr (maps_std fun i j hij => ?_))
  rw [Matrix.inv_def, Matrix.smul_mul, Matrix.smul_apply, h i j hij, smul_zero]

/-- **Doubt 2, change of adapted frame on one arc.** Two formal transports along the same arc
(the same infinite set `Z` of parameters, the same embedding `σ`) whose connections specialize
to the same analytic connection `ω`, and whose frames specialize to frames `G₁`, `G₂` that give
the same filtered flag wherever both are units (as two frames adapted to the Hodge flag do, by
`PeriodVariation.Adapts`), have the same formal arc flag, possibly with different labels. -/
theorem arcFlag_eq_of_adapted [DecidableEq n] [CharZero K] (σ : K →+* C) {Z : Set C}
    (hZ : Z.Infinite) (W₁ W₂ : FormalTransport K n) (h₁ : W₁.Ready) (h₂ : W₂.Ready)
    (ω G₁ G₂ : C → Matrix n n C)
    (hω₁ : ∀ r c, SpecializesOn σ Z (W₁.ω r c) (fun z => ω z r c))
    (hω₂ : ∀ r c, SpecializesOn σ Z (W₂.ω r c) (fun z => ω z r c))
    (hG₁ : ∀ r c, SpecializesOn σ Z (W₁.G r c) (fun z => G₁ z r c))
    (hG₂ : ∀ r c, SpecializesOn σ Z (W₂.G r c) (fun z => G₂ z r c))
    (adapt : ∀ z ∈ Z, IsUnit (G₁ z) → IsUnit (G₂ z) →
      push (G₁ z) (std W₁.e) = push (G₂ z) (std W₂.e)) :
    W₁.F = W₂.F := by
  -- The same connection, hence the same transport.
  have hω : W₁.ω = W₂.ω := by
    refine Matrix.ext fun r c => ?_
    have d : SpecializesOn σ Z (W₁.ω r c - W₂.ω r c) (fun z => ω z r c - ω z r c) :=
      RationalSpec.sub (hω₁ r c) (hω₂ r c)
    exact sub_eq_zero.mp (RationalSpec.eq_zero_of_infinite d subset_rfl hZ fun y _ => sub_self _)
  have hP : W₁.P = W₂.P := by
    unfold FormalTransport.P
    rw [hω]
  -- Off finitely many parameters both frames are units.
  have hd₁ : SpecializesOn σ Z W₁.G.det (fun z => (G₁ z).det) := RationalSpec.det hG₁
  have hd₂ : SpecializesOn σ Z W₂.G.det (fun z => (G₂ z).det) := RationalSpec.det hG₂
  have nz₁ : W₁.G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h₁).ne_zero
  have nz₂ : W₂.G.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp h₂).ne_zero
  set Z₀ := Z \ ({y ∈ Z | (G₁ y).det = 0} ∪ {y ∈ Z | (G₂ y).det = 0}) with hZ₀
  have inf : Z₀.Infinite := hZ.sdiff
    ((RationalSpec.finite_zeros hd₁ nz₁).union (RationalSpec.finite_zeros hd₂ nz₂))
  have sub : Z₀ ⊆ Z := Set.sdiff_subset
  have unit₁ : ∀ y ∈ Z₀, IsUnit (G₁ y) := fun y hy => (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr fun e => hy.2 (Or.inl ⟨hy.1, e⟩))
  have unit₂ : ∀ y ∈ Z₀, IsUnit (G₂ y) := fun y hy => (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr fun e => hy.2 (Or.inr ⟨hy.1, e⟩))
  -- The two transition identities hold formally.
  have f₁ : ∀ i j, W₂.e j < W₁.e i → (W₂.G.adjugate * W₁.G) j i = 0 := fun i j hij =>
    RationalSpec.eq_zero_of_infinite (b := fun y => ((G₂ y).adjugate * G₁ y) j i)
      (RationalSpec.mulEntry (RationalSpec.adjugate hG₂) hG₁ j i) sub inf fun y hy =>
      adjugate_entry_of_push_eq (unit₂ y hy) (adapt y (sub hy) (unit₁ y hy) (unit₂ y hy)) i j hij
  have f₂ : ∀ i j, W₁.e j < W₂.e i → (W₁.G.adjugate * W₂.G) j i = 0 := fun i j hij =>
    RationalSpec.eq_zero_of_infinite (b := fun y => ((G₁ y).adjugate * G₂ y) j i)
      (RationalSpec.mulEntry (RationalSpec.adjugate hG₁) hG₂ j i) sub inf fun y hy =>
      adjugate_entry_of_push_eq (unit₁ y hy)
        (adapt y (sub hy) (unit₁ y hy) (unit₂ y hy)).symm i j hij
  -- Over the Laurent field.
  let φ := algebraMap K⟦X⟧ K⸨X⸩
  have u₁ : IsUnit (W₁.G.map φ) := (RingHom.mapMatrix φ).isUnit_map h₁
  have u₂ : IsUnit (W₂.G.map φ) := (RingHom.mapMatrix φ).isUnit_map h₂
  have adj (A B : Matrix n n K⟦X⟧) : (A.map φ).adjugate * B.map φ = (A.adjugate * B).map φ := by
    rw [Matrix.map_mul]
    congr 1
    exact (RingHom.map_adjugate φ A).symm
  have l₁ : push (W₁.G.map φ) (std W₁.e) ≤ push (W₂.G.map φ) (std W₂.e) :=
    push_le_of_adjugate_entry u₂ fun i j hij => by rw [adj, Matrix.map_apply, f₁ i j hij, map_zero]
  have l₂ : push (W₂.G.map φ) (std W₂.e) ≤ push (W₁.G.map φ) (std W₁.e) :=
    push_le_of_adjugate_entry u₁ fun i j hij => by rw [adj, Matrix.map_apply, f₂ i j hij, map_zero]
  change push ((W₁.P * W₁.G).map φ) (std W₁.e) = push ((W₂.P * W₂.G).map φ) (std W₂.e)
  rw [Matrix.map_mul, Matrix.map_mul, push_mul, push_mul, hP, le_antisymm l₁ l₂]

end SectionConjecture.LogBound.SeedCategory
