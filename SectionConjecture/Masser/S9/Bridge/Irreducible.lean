import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Point.Cart
import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-!
# S9a, M3: forms nonvanishing somewhere on a geometrically integral variety

For `𝔛` of finite type over a field `k`, geometrically integral, and an embedding
`φ₀ : k → K` into an algebraically closed field, the `K`-points over `φ₀` meet any two
nonempty "nonvanishing loci" of homogeneous forms in a generating family of a line bundle
simultaneously. The proof passes to the base change `𝔛_K`, which is integral (hence
irreducible), and uses the density of rational points (Nullstellensatz).
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.Masser.Bridge

variable {k K : Type} [Field k] [Field K] (𝔛 : SchFT k) (φ₀ : k →+* K)

/-- At a point with values in a field, a raw function is nonzero iff it is a unit. -/
theorem eval_ne_zero_iff {X : Scheme.{0}} (x : X.pt K) (t : X.Raw) :
    x.eval t ≠ 0 ↔ IsUnit (t x.support) := by
  rw [Scheme.pt.eval_def]
  constructor
  · intro h
    exact (isUnit_map_iff x.evalOs _).mp (isUnit_iff_ne_zero.mpr h)
  · intro h
    exact (h.map x.evalOs).ne_zero

variable {σ : Type} {L : 𝔛.X.Line} {s : σ → 𝔛.X.Raw}

/-- The form `p` in the sections `s`, on the base change. -/
noncomputable def baseForm (s : σ → 𝔛.X.Raw) (p : MvPolynomial σ K) :
    (𝔛.baseChange (Sp.map φ₀)).X.Raw :=
  (𝔛.baseChange (Sp.map φ₀)).π.polyRaw (fun i => (𝔛.cart (Sp.map φ₀)).hom.rawMap (s i)) p

theorem eval_baseForm (x : (𝔛.baseChange (Sp.map φ₀)).ratPt) (p : MvPolynomial σ K) :
    x.val.eval (baseForm 𝔛 φ₀ s p) =
      eval (fun i => ((𝔛.cart (Sp.map φ₀)).ratEquiv x).val.eval (s i)) p := by
  rw [baseForm, Scheme.pt.eval_polyRaw, x.property, Sp.toRingHom_pt]
  simp only [SFT.Cart.ratEquiv_val, Scheme.pt.eval_pt]
  rfl

variable [IsAlgClosed K] [GeometricallyIntegral 𝔛.π]

/-- Two homogeneous forms in a generating family, each nonzero at some `K`-point over
`φ₀`, are simultaneously nonzero at some `K`-point over `φ₀`. -/
theorem exists_eval_ne_zero_and (hs : L.Generates s) {p q : MvPolynomial σ K} {m n : ℕ}
    (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous n)
    (hx : ∃ x : 𝔛.pt (Sp.pt φ₀), eval (fun i => x.val.eval (s i)) p ≠ 0)
    (hy : ∃ y : 𝔛.pt (Sp.pt φ₀), eval (fun i => y.val.eval (s i)) q ≠ 0) :
    ∃ z : 𝔛.pt (Sp.pt φ₀), eval (fun i => z.val.eval (s i)) p ≠ 0 ∧
      eval (fun i => z.val.eval (s i)) q ≠ 0 := by
  set Y := 𝔛.baseChange (Sp.map φ₀)
  set a := 𝔛.cart (Sp.map φ₀)
  have : IsIntegral Y.X :=
    pullback_of_geometrically (GeometricallyIntegral.geometrically_isIntegral (f := 𝔛.π))
      K (Sp.map φ₀)
  have hreg : ∀ (r : MvPolynomial σ K) (d : ℕ), r.IsHomogeneous d → ∀ y : Y.X,
      ((a.hom.lineMap L) ^ d).RegAt y (baseForm 𝔛 φ₀ s r) := fun r d hr y =>
    Scheme.Hom.regAt_polyRaw_hom _ hr fun i => (hs.reg i).pull a.hom y
  have hmem : ∀ (r : MvPolynomial σ K) (d : ℕ), r.IsHomogeneous d →
      ∀ x : Y.ratPt, x.val.support ∈ Y.X.unitOpen (baseForm 𝔛 φ₀ s r) ↔
        eval (fun i => (a.ratEquiv x).val.eval (s i)) r ≠ 0 := by
    intro r d hr x
    rw [(hreg r d hr _).mem_unitOpen, ← eval_ne_zero_iff, eval_baseForm]
  obtain ⟨x, hx⟩ := hx
  obtain ⟨y, hy⟩ := hy
  obtain ⟨x', rfl⟩ := a.ratEquiv.surjective x
  obtain ⟨y', rfl⟩ := a.ratEquiv.surjective y
  have hU : ((Y.X.unitOpen (baseForm 𝔛 φ₀ s p) : Set Y.X) ∩
      Y.X.unitOpen (baseForm 𝔛 φ₀ s q)).Nonempty :=
    nonempty_preirreducible_inter (Y.X.unitOpen _).isOpen (Y.X.unitOpen _).isOpen
      ⟨_, (hmem p m hp x').mpr hx⟩ ⟨_, (hmem q n hq y').mpr hy⟩
  obtain ⟨z', hz'⟩ := SFT.exists_ratPt_mem hU
    (((Y.X.unitOpen _).isOpen.inter (Y.X.unitOpen _).isOpen).isLocallyClosed)
  exact ⟨a.ratEquiv z', (hmem p m hp z').mp hz'.1, (hmem q n hq z').mp hz'.2⟩

end SectionConjecture.Masser.Bridge
