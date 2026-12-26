import SectionConjecture.LogBound.PlaneAnchor.TwoRows

/-!
# Node abscissae on the moving chart

Use the monomial jets a second time, with the new denominator. The condition
on a general numerator in #3259 now controls all the critical and node
comparisons on this chart. Four simultaneous first jets use power ≥ 7.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry OAI.NumberTheory.Transcendence.Groups

namespace RowSelection

variable {ι : Type} [Fintype ι]

/-- A joining point or one member of a double value, expressed on a set of jets. -/
def marked (Z : Set ((ι → ℂ) × (ι → ℂ))) (a b : ι → ℂ)
    (x : (ι → ℂ) × (ι → ℂ)) : Prop :=
  a ⬝ᵥ x.1 = 0 ∨ ∃ y ∈ Z, x ≠ y ∧ a ⬝ᵥ x.1 = a ⬝ᵥ y.1 ∧ b ⬝ᵥ x.1 = b ⬝ᵥ y.1

/-- The independent incidence estimate of #3259 after #3100. -/
def BranchInput : Prop :=
  ∀ {ι : Type} [Fintype ι]
    {Z : Set ((ι → ℂ) × (ι → ℂ))} (_hc : ZConstructible Z)
    (a : ι → ℂ) (_ha : ∀ t : ℂ, Set.Finite {x ∈ Z | a ⬝ᵥ x.1 = t})
    (_jets : ∀ m : ℕ, m ≤ 4 → ∀ x : Fin m → (ι → ℂ) × (ι → ℂ),
      (∀ i, x i ∈ Z) → Function.Injective x →
      ∀ r s : Fin m → ℂ, ∃ c : ι → ℂ,
        ∀ i, c ⬝ᵥ (x i).1 = r i ∧ c ⬝ᵥ (x i).2 = s i),
    ∃ U : Set (ι → ℂ), ZOpen U ∧ U.Nonempty ∧ ∀ b ∈ U,
      (∀ x ∈ Z, marked Z a b x → ∀ y ∈ Z,
        b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → b ⬝ᵥ y.2 ≠ 0) ∧
      (∀ x ∈ Z, marked Z a b x → ∀ y ∈ Z, marked Z a b y →
        b ⬝ᵥ x.1 = b ⬝ᵥ y.1 → a ⬝ᵥ x.1 = a ⬝ᵥ y.1)

end RowSelection

namespace JoiningSection

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι] (c d : (Fin n → J.ι) → ℂ)

/-- The first affine coordinate vanishes along the joining line. -/
abbrev ordinate := J.coord * C.X.rinv (J.planeSection c)

theorem ordinate_regular : C.X.RegOn (J.movingChart c) (J.ordinate c) :=
  fun x hx => (J.regular x).mul_rinv (J.planeSection_regular c x)
    (Scheme.isUnit_of_mem_unitOpen hx)

abbrev scaled := JetRead.sections J.s n (C.X.rinv (J.planeSection c))

theorem scaled_regular (j : Fin n → J.ι) :
    C.X.RegOn (J.movingChart c) (J.scaled c j) :=
  fun x hx => (J.regular_numer j x).mul_rinv (J.planeSection_regular c x)
    (Scheme.isUnit_of_mem_unitOpen hx)

theorem scaled_unit (x : C.ratPt) (hx : x.val.support ∈ J.movingChart c) :
    IsUnit (C.X.rinv (J.planeSection c) x.val.support) :=
  IsUnit.of_mul_eq_one _ ((mul_comm ..).trans
    (Scheme.mul_rinv (Scheme.isUnit_of_mem_unitOpen hx)))

theorem moving_linear : J.movingRatio c d = C.π.linCombo d (J.scaled c) := by
  unfold scaled JetRead.sections movingRatio
  rw [Scheme.Hom.linCombo_mul]

theorem moving_value (x : C.ratPt) :
    x.val.eval (J.movingRatio c d) = d ⬝ᵥ fun i => x.val.eval (J.scaled c i) := by
  rw [J.moving_linear]
  simp only [Scheme.Hom.linCombo, map_sum, map_mul, Scheme.Hom.eval_spCoord,
    x.property, Sp.toRingHom_pt, RingHom.id_apply, dotProduct]

theorem moving_derivative (x : C.ratPt) (v : C.π.Tangent x.val) :
    v.raw (J.movingRatio c d) = d ⬝ᵥ fun i => v.raw (J.scaled c i) := by
  rw [J.moving_linear]
  exact SFT.Perturbation.tangent_linCombo x (J.scaled c) d v

theorem scaled_injective (hn : 0 < n) :
    Set.InjOn (fun x : C.ratPt => fun i => x.val.eval (J.scaled c i))
      {x | x.val.support ∈ J.movingChart c} := by
  intro x hx y hy e
  by_contra h
  obtain ⟨b, he⟩ := J.two_values hn h (1, 0)
  have ex : b ⬝ᵥ J.values x = 1 := congrArg Prod.fst he
  have ey : b ⬝ᵥ J.values y = 0 := congrArg Prod.snd he
  have hc : c ⬝ᵥ J.values x ≠ 0 :=
    J.planeSection_eval c x ▸ ((Scheme.isUnit_of_mem_unitOpen hx).map x.val.evalOs).ne_zero
  have same := (J.moving_value c b x).trans ((congrArg (b ⬝ᵥ ·) e).trans
    (J.moving_value c b y).symm)
  rw [movingRatio_eval, movingRatio_eval, ex, ey, zero_div] at same
  exact (div_ne_zero one_ne_zero hc) same

/-- A curve point lying over the joining line or a double value. -/
def atNode (x : C.ratPt) : Prop :=
  x.val.eval (J.ordinate c) = 0 ∨ ∃ y : C.ratPt, y.val.support ∈ J.movingChart c ∧
    x ≠ y ∧ x.val.eval (J.ordinate c) = y.val.eval (J.ordinate c) ∧
    x.val.eval (J.movingRatio c d) = y.val.eval (J.movingRatio c d)

/-- All points over a node abscissa are unramified, and any node over the
same abscissa is the same plane point. -/
def Separated : Prop :=
  ∀ x : C.ratPt, x.val.support ∈ J.movingChart c → J.atNode c d x →
    ∀ y : C.ratPt, y.val.support ∈ J.movingChart c →
      x.val.eval (J.movingRatio c d) = y.val.eval (J.movingRatio c d) →
      (∃ v : C.π.Tangent y.val, v.raw (J.movingRatio c d) ≠ 0) ∧
      (J.atNode c d y → x.val.eval (J.ordinate c) = y.val.eval (J.ordinate c))


variable {J c}

open RowSelection

/-- A general numerator separates nodes and avoids critical values there.
This is a statement about the curve itself, including all its joining points. -/
theorem branch_open [Smooth C.π] [IsProjective C.π]
    (H : Inputs) (A : BranchInput) (hc : J.Denominator c)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 7 ≤ n) :
    ∃ W : Set ((Fin n → J.ι) → ℂ), ZOpen W ∧ W.Nonempty ∧
      ∀ d ∈ W, J.Separated c d := by
  obtain ⟨v, hv, hz, _⟩ :=
    H.family C hd (J.movingChart c) (J.scaled c) (J.scaled_regular c)
  let F (x : C.ratPt) := JetRead.rows (J.scaled c) x (v x)
  let U := {x : C.ratPt | x.val.support ∈ J.movingChart c}
  let Z := F '' U
  obtain ⟨a, ha⟩ := J.exists_coefficients
  have ea : J.movingRatio c a = J.ordinate c :=
    congrArg (· * C.X.rinv (J.planeSection c)) ha
  have val (x : C.ratPt) : a ⬝ᵥ (F x).1 = x.val.eval (J.ordinate c) := by
    rw [← ea]
    exact (J.moving_value c a x).symm
  have ht (t : ℂ) : Set.Finite {p ∈ Z | a ⬝ᵥ p.1 = t} := by
    refine ((finite_pencil hc (by omega) t).image F).subset ?_
    rintro _ ⟨⟨x, hx, rfl⟩, h⟩
    refine ⟨x, ⟨hx, ?_⟩, rfl⟩
    rw [val, ordinate, map_mul, Scheme.pt.eval_rinv, ← div_eq_mul_inv] at h
    exact h
  have jets (m : ℕ) (hm : m ≤ 4) (x : Fin m → _) (hx : ∀ i, x i ∈ Z)
      (hi : Function.Injective x) (r s : Fin m → ℂ) :
      ∃ b : (Fin n → J.ι) → ℂ, ∀ i, b ⬝ᵥ (x i).1 = r i ∧ b ⬝ᵥ (x i).2 = s i := by
    choose y hy ey using hx
    have inj : Function.Injective y := fun i j e =>
      hi ((ey i).symm.trans ((congrArg F e).trans (ey j)))
    obtain ⟨b, hb⟩ := JetRead.interpolate J.gen.hasCoords (C.X.rinv (J.planeSection c))
      y inj (fun i => J.scaled_unit c _ (hy i)) (fun i => v (y i)) (fun i => hv _)
      (n := n) (by rw [Fintype.card_fin]; omega) r s
    exact ⟨b, fun i => by rw [← ey i]; exact hb i⟩
  obtain ⟨W, hw, hne, he⟩ := A hz a ht jets
  refine ⟨W, hw, hne, fun b hb => ?_⟩
  have val' (x : C.ratPt) : b ⬝ᵥ (F x).1 = x.val.eval (J.movingRatio c b) :=
    (J.moving_value c b x).symm
  have mem (x : C.ratPt) (hx : x ∈ U) : F x ∈ Z := ⟨x, hx, rfl⟩
  have mark (x : C.ratPt) (hx : x ∈ U) (h : J.atNode c b x) : marked Z a b (F x) := by
    rcases h with h | ⟨y, hy, ne, e, e'⟩
    · exact Or.inl ((val x).trans h)
    refine Or.inr ⟨F y, mem y hy, fun r => ne ?_, ?_, ?_⟩
    · exact J.scaled_injective c (by omega) hx hy (congrArg Prod.fst r)
    · rw [val, val, e]
    · rw [val', val', e']
  intro x hx mx y hy e
  have eq : b ⬝ᵥ (F x).1 = b ⬝ᵥ (F y).1 := by rw [val', val', e]
  obtain ⟨ht', hn'⟩ := he b hb
  constructor
  · refine ⟨v y, ?_⟩
    rw [moving_derivative]
    exact ht' _ (mem x hx) (mark x hx mx) _ (mem y hy) eq
  · intro my
    rw [← val, ← val]
    exact hn' _ (mem x hx) (mark x hx mx) _ (mem y hy) (mark y hy my) eq

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection
