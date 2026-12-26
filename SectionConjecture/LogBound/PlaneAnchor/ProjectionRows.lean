import SectionConjecture.LogBound.PlaneAnchor.PlaneReadings
import OAI.NumberTheory.Transcendence.Geo.Smooth.Perturb
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Groups.Affine.Fiber

/-!
# Simultaneous choice of the two plane rows

The three inputs below are the independent projection problems. The point of
the reduction is that all three apply on the same coefficient space, with the
first coordinate fixed over the original field. The conclusion records both
the joining points and affine derivatives on the actual complex curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Groups

namespace JoiningSection

open OAI.NumberTheory.Transcendence LineBundle

variable {K : Type} [Field K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι] (c : (Fin n → J.ι) → K)

/-- A regular representative on the chart for the chosen affine coordinate. -/
abbrev affineRow := C.π.linCombo c J.ratios

theorem affineRow_regular : C.X.RegOn J.chart (J.affineRow c) := by
  have hu : (J.L ^ n).RegOn J.chart (unitize J.coord).val :=
    (J.regular.regOn _).unitize fun _ => Scheme.isUnit_of_mem_unitOpen
  change C.X.RegOn J.chart (C.π.linCombo c (fun i => J.numer i * J.multiplier))
  rw [Scheme.Hom.linCombo_mul, mul_comm]
  exact hu.frame_iff'.mp ((J.planeSection_regular c).regOn _)

theorem affineRow_eval (x : C.ratPt) :
    x.val.eval (J.affineRow c) = c ⬝ᵥ fun i => x.val.eval (J.ratios i) := by
  simp only [affineRow, Scheme.Hom.linCombo, map_sum, map_mul, Scheme.Hom.eval_spCoord,
    x.property, Sp.toRingHom_pt, RingHom.id_apply, dotProduct]

theorem affineRow_derivative (x : C.ratPt) (v : C.π.Tangent x.val) :
    v.raw (J.affineRow c) = c ⬝ᵥ fun i => v.raw (J.ratios i) :=
  SFT.Perturbation.tangent_linCombo x J.ratios c v

end JoiningSection

namespace RowSelection

variable {ι : Type} [Fintype ι]

/-- Read both affine coordinates at once. -/
def pair (u : (ι → ℂ) × (ι → ℂ)) (p : ι → ℂ) : ℂ × ℂ :=
  (u.1 ⬝ᵥ p, u.2 ⬝ᵥ p)

/-- Projective selection inputs from #3234, #3187 (after #3100) and #3243.
Each field is a general statement independent of the chosen curve. -/
structure Inputs : Prop where
  family : ∀ {ι : Type} [Fintype ι]
    (C : SchFT ℂ) [Smooth C.π] (_hd : ∀ x, C.π.rdim x = 1)
    (U : C.X.Opens) (s : ι → C.X.Raw) (_hs : ∀ i, C.X.RegOn U (s i)),
    ∃ v : ∀ x : C.ratPt, C.π.Tangent x.val, (∀ x, v x ≠ 0) ∧
      let Z := (fun x : C.ratPt =>
        (fun i => x.val.eval (s i), fun i => (v x).raw (s i))) ''
        {x : C.ratPt | x.val.support ∈ U}
      ZConstructible Z ∧ zdim Z ≤ 1
  nodal : ∀ {ι : Type} [Fintype ι]
    {Z : Set ((ι → ℂ) × (ι → ℂ))} (_hc : ZConstructible Z)
    (_hd : zdim Z ≤ 1)
    (_tangent : ∀ p ∈ Z, p.2 ≠ 0)
    (_pairs : ∀ p ∈ Z, ∀ q ∈ Z, p ≠ q →
      Function.Surjective fun u : ι → ℂ =>
        (u ⬝ᵥ (p.1 - q.1), u ⬝ᵥ p.2, u ⬝ᵥ q.2))
    (_triples : ∀ p ∈ Z, ∀ q ∈ Z, ∀ r ∈ Z, p ≠ q → p ≠ r → q ≠ r →
      Function.Surjective fun u : ι → ℂ => (u ⬝ᵥ (p.1 - q.1), u ⬝ᵥ (p.1 - r.1))),
    ∃ U : Set ((ι → ℂ) × (ι → ℂ)), ZOpen U ∧ U.Nonempty ∧ ∀ u ∈ U,
      (∀ p ∈ Z, pair u p.2 ≠ 0) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, p ≠ q → pair u p.1 = pair u q.1 →
        (pair u p.2).1 * (pair u q.2).2 ≠ (pair u q.2).1 * (pair u p.2).2) ∧
      (∀ p ∈ Z, ∀ q ∈ Z, ∀ r ∈ Z, pair u p.1 = pair u q.1 →
        pair u p.1 = pair u r.1 → p = q ∨ p = r ∨ q = r)
  joining : ∀ {ι : Type} [Fintype ι]
    {K α : Type} [Field K] [Infinite K] [Finite α]
    (σ : K →+* ℂ) (e : α → ι → ℂ)
    (_one : ∀ a, ∃ c, c ⬝ᵥ e a ≠ 0)
    (_two : ∀ a b, a ≠ b → Function.Surjective fun c => (c ⬝ᵥ e a, c ⬝ᵥ e b))
    {U : Set ((ι → ℂ) × (ι → ℂ))} (_hu : ZOpen U) (_hne : U.Nonempty),
    ∃ c d : ι → K, (σ ∘ c, σ ∘ d) ∈ U ∧
      (∀ a, (σ ∘ c) ⬝ᵥ e a ≠ 0) ∧
      (∀ a b, a ≠ b →
        ((σ ∘ c) ⬝ᵥ e a) * ((σ ∘ d) ⬝ᵥ e b) ≠
          ((σ ∘ c) ⬝ᵥ e b) * ((σ ∘ d) ⬝ᵥ e a))

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}

def value (f g : C.X.Raw) (x : C.ratPt) : ℂ × ℂ :=
  (x.val.eval f, x.val.eval g)

def slope (f g : C.X.Raw) {x : C.ratPt} (v : C.π.Tangent x.val) : ℂ × ℂ :=
  (v.raw f, v.raw g)

/-- Immersion, transverse double values, and no three distinct points in a fibre.
Both regular functions are fixed before choosing any point. -/
structure AffineTests (U : C.X.Opens) (f g : C.X.Raw)
    (v : ∀ x : C.ratPt, C.π.Tangent x.val) : Prop where
  first : C.X.RegOn U f
  second : C.X.RegOn U g
  nonzero : ∀ x, v x ≠ 0
  tangent : ∀ x, x.val.support ∈ U → slope f g (v x) ≠ 0
  double : ∀ x, x.val.support ∈ U → ∀ y, y.val.support ∈ U →
    x ≠ y → value f g x = value f g y →
    (slope f g (v x)).1 * (slope f g (v y)).2 ≠ (slope f g (v y)).1 * (slope f g (v x)).2
  triple : ∀ x : C.ratPt, x.val.support ∈ U → ∀ y : C.ratPt, y.val.support ∈ U →
    ∀ z : C.ratPt, z.val.support ∈ U → value f g x = value f g y →
    value f g x = value f g z → x = y ∨ x = z ∨ y = z

variable (J : JoiningSection C P Q n) [Fintype J.ι]

/-- Conditions on the same two rows, including distinctness on the joining divisor. -/
structure Tests (c d : (Fin n → J.ι) → ℂ) : Prop where
  away : ∃ v, AffineTests J.chart (J.affineRow c) (J.affineRow d) v
  unit : ∀ x : C.ratPt, x.val.eval J.coord = 0 → c ⬝ᵥ J.values x ≠ 0
  separate : ∀ x y : C.ratPt, x.val.eval J.coord = 0 → y.val.eval J.coord = 0 →
    x ≠ y → (c ⬝ᵥ J.values x) * (d ⬝ᵥ J.values y) ≠ (c ⬝ᵥ J.values y) * (d ⬝ᵥ J.values x)

omit [Fintype J.ι] in
theorem finite_zero [Smooth C.π] [IsProjective C.π] (hd : ∀ z, C.π.rdim z = 1) :
    Finite {x : C.ratPt // x.val.eval J.coord = 0} := by
  have : Finite J.divisor.ratPt := J.finite_geometric hd (Sp.pt (.id ℂ))
  have h : {x : C.ratPt | x.val.eval J.coord = 0} =
      Set.range ((C.closedImm J.I).pt : J.divisor.ratPt → C.ratPt) := by
    ext x
    exact (J.mem_support_iff x.val).symm.trans (J.point_range x).symm
  have hf : {x : C.ratPt | x.val.eval J.coord = 0}.Finite :=
    h.symm ▸ Set.finite_range _
  exact hf

/-- The finite and affine conditions use a single ground-field choice. -/
theorem choose [Smooth C.π] [IsProjective C.π] (H : Inputs)
    {K : Type} [Field K] [Infinite K] (σ : K →+* ℂ)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 5 ≤ n) :
    ∃ c d : (Fin n → J.ι) → K, Tests J (σ ∘ c) (σ ∘ d) := by
  obtain ⟨v, hv, hc, hdim⟩ := H.family C hd J.chart J.ratios J.regular_ratios
  let F (x : C.ratPt) := JetRead.rows J.ratios x (v x)
  let U := {x : C.ratPt | x.val.support ∈ J.chart}
  obtain ⟨ht, hp, hq⟩ := JetRead.separates J.gen.hasCoords J.multiplier U
    (fun x _ => J.multiplier_unit _) v hv hn
  obtain ⟨W, ho, hw, hW⟩ := H.nodal hc hdim ht hp hq
  let A := {x : C.ratPt // x.val.eval J.coord = 0}
  have : Finite A := finite_zero J hd
  obtain ⟨c, d, hcd, h₁, h₂⟩ := H.joining σ (fun x : A => J.values x.val)
    (fun x => J.one_value x.val)
    (fun _ _ h => J.two_values (by omega) (fun e => h (Subtype.ext e))) ho hw
  refine ⟨c, d, ?_, fun x hx => h₁ ⟨x, hx⟩, fun x y hx hy h =>
    h₂ ⟨x, hx⟩ ⟨y, hy⟩ (fun e => h (congrArg Subtype.val e))⟩
  let u := (σ ∘ c, σ ∘ d)
  obtain ⟨hT, hD, hN⟩ := hW u hcd
  have hi : Set.InjOn F U := fun _ hx _ hy e =>
    J.ratios_injective (by omega) hx hy (congrArg Prod.fst e)
  let f := J.affineRow (σ ∘ c)
  let g := J.affineRow (σ ∘ d)
  have val (x : C.ratPt) : value f g x = pair u (F x).1 :=
    Prod.ext (J.affineRow_eval _ _) (J.affineRow_eval _ _)
  have der (x : C.ratPt) : slope f g (v x) = pair u (F x).2 :=
    Prod.ext (J.affineRow_derivative _ _ _) (J.affineRow_derivative _ _ _)
  have mem (x : C.ratPt) (hx : x ∈ U) : F x ∈ F '' U := ⟨x, hx, rfl⟩
  refine ⟨v, J.affineRow_regular _, J.affineRow_regular _, hv, ?_, ?_, ?_⟩
  · intro x hx
    rw [der]
    exact hT _ (mem x hx)
  · intro x hx y hy h e
    rw [der, der]
    exact hD _ (mem x hx) _ (mem y hy) (fun r => h (hi hx hy r))
      ((val x).symm.trans (e.trans (val y)))
  · intro x hx y hy z hz e₁ e₂
    rcases hN _ (mem x hx) _ (mem y hy) _ (mem z hz)
        ((val x).symm.trans (e₁.trans (val y))) ((val x).symm.trans (e₂.trans (val z))) with
      e | e | e
    · exact Or.inl (hi hx hy e)
    · exact Or.inr (Or.inl (hi hx hz e))
    · exact Or.inr (Or.inr (hi hy hz e))

end RowSelection

namespace JoiningSection

variable {K : Type} [Field K] [Infinite K] {C : SchFT K} {P Q : C.ratPt} {n : ℕ}
  (J : JoiningSection C P Q n) [Fintype J.ι]
  {D : SchFT ℂ} {σ : K →+* ℂ} (a : SFT.Cart (Sp.map σ) D C)

local instance : Fintype (J.baseChange a).ι := inferInstanceAs (Fintype J.ι)

/-- Produce the finite morphism over K and verify the projection tests after
base change, using one choice of two ground-field rows. -/
theorem exists_projection [Smooth C.π] [IsProjective C.π] (H : RowSelection.Inputs)
    (hd : ∀ z, C.π.rdim z = 1) (hn : 5 ≤ n) :
    ∃ (c d : (Fin n → J.ι) → K) (h : (J.L ^ n).Generates (J.planeTriple c d)),
      IsFinite (planeMap h).hom ∧ RowSelection.Tests (J.baseChange a) (σ ∘ c) (σ ∘ d) := by
  have : Smooth D.π := a.smooth_π
  have : IsProjective D.π := IsProjective.of_isPullback a.pb inferInstance
  obtain ⟨c, d, ht⟩ := RowSelection.choose (J.baseChange a) H σ
    (fun z => (a.rdim_π z).trans (hd _)) hn
  have h := J.plane_generates_of_baseChange c d a ht.unit
  exact ⟨c, d, h, planeMap_finite h (by omega), ht⟩

end JoiningSection
end SectionConjecture.LogBound.PlaneAnchor
