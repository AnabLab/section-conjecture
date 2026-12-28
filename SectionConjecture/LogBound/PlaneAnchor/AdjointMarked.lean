import SectionConjecture.LogBound.PlaneAnchor.AdjointSpecialize
import SectionConjecture.LogBound.PlaneAnchor.AdjointExtension

/-!
# The plane adjoints in the given marking

An equivalence of indices assigns the columns of the projective
lift to the original marking. The low labels index the regular
differentials. All period and extension tests use the same loops.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial PlaneTest Adjoint
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Geo LogFam

private theorem independent_periods [Comparison]
    {B : Hall} {ι : Type} [DecidableEq ι] [Fintype ι] {X U : Cell (SchFT B.A)}
    {j : U ⟶ X} {m : Marking B ι X 1} {a : ι → U.HN 1}
    (P : Readings j m a)
    (s : B.Mark) [IsAffine (P.fib s).Y.X] {I : Type} (index : ι ↪ I)
    (w : I → ((NΓ ℂ).obj (op (P.fib s).Y)).E 1)
    (hi : LinearIndependent ℂ fun i => ((NΓ ℂ).obj (op (P.fib s).Y)).cl (w i))
    (rep : ∀ i, (Cell.single (P.fib s).Y).fromN 1
      ((P.fib s).v.pullN 1 (a i)) =
        (P.fib s).Y.formsD 1 (((NΓ ℂ).obj (op (P.fib s).Y)).cl (w (index i)))) :
    IsUnit (P.matrix j m a s) := by
  have : Smooth (P.fib s).Y.π := (P.fib s).smooth
  refine P.isUnit_of_affine _ _ _ s ?_
  have eq (i : ι) : ((NΓ ℂ).obj (op (P.fib s).Y)).cl (P.forms s i).ω =
      ((NΓ ℂ).obj (op (P.fib s).Y)).cl (w (index i)) := by
    apply AffineReadings.formsD_injective (P.fib s).Y 1
    exact (P.forms s i).rep.symm.trans (rep i)
  rw [funext eq]
  exact hi.comp index index.injective

private theorem independent_plane [Comparison]
    {B : Hall} {ι : Type} [DecidableEq ι] [Fintype ι] (P : MarkedPlane B ι)
    (s : B.Mark) [IsAffine (P.loops s).Y.X] {I : Type} (index : ι ↪ I)
    (w : I → ((NΓ ℂ).obj (op (P.loops s).Y)).E 1)
    (hi : LinearIndependent ℂ fun i => ((NΓ ℂ).obj (op (P.loops s).Y)).cl (w i))
    (rep : ∀ i, (Cell.single (P.loops s).Y).fromN 1
      ((Cell.Along.singleCart (P.cart s)).pullN 1
        (Cell.pullN 1 (Cell.singleMap P.j) (P.z i))) =
        (P.loops s).Y.formsD 1 (((NΓ ℂ).obj (op (P.loops s).Y)).cl (w (index i)))) :
    IsUnit (P.matrix s) := by
  have : IsAffine (P.readings.fib s).Y.X := inferInstanceAs (IsAffine (P.loops s).Y.X)
  refine independent_periods P.readings s index w hi ?_
  intro i
  have h := rep i
  rw [P.hz, ← P.projection s] at h
  dsimp only [MarkedPlane.readings, readingsOfColumns, GeometricLoop.fibre, MarkedPlane.a]
  exact h

/-- Keep the affine rank condition independent of the implementation
of the chosen system of loops. -/
private def RankAt {B : Hall} {X V : SchFT B.A} {n : Type}
    (j : V ⟶ X) (z : n → (Cell.single X).HN 1) (s : B.Mark) (Y : SchFT ℂ)
    (t : SFT.Cart (Sp.map (B.eval s)) Y V) : Prop :=
  IsAffine Y.X ∧ ∃ w : n → ((NΓ ℂ).obj (op Y)).E 1,
    (∀ k, (Cell.single Y).fromN 1 ((Cell.Along.singleCart t).pullN 1
        (Cell.pullN 1 (Cell.singleMap j) (z k))) =
      Y.formsD 1 (((NΓ ℂ).obj (op Y)).cl (w k))) ∧
    LinearIndependent ℂ (fun k => ((NΓ ℂ).obj (op Y)).cl (w k))

private theorem rankAt_unit [Comparison]
    {B : Hall} {ι : Type} [DecidableEq ι] [Fintype ι] (P : MarkedPlane B ι)
    (s : B.Mark) (h : RankAt (B := B) P.j P.z s (P.loops s).Y (P.cart s)) :
    IsUnit (P.matrix s) := by
  obtain ⟨aff, w, rep, hi⟩ := h
  exact independent_plane P s (Function.Embedding.refl ι) w hi rep

variable {H : Hall} [IsNoetherianRing H.A] {d : ℕ} (c : Terms d → H.A)
    (N : Splits (form c) d) (hd : 3 ≤ d) (g : Generator c 1 2) (L : Lifted c N g)
    [Smooth (model c).sft.π] (dim : ∀ x, (model c).sft.π.rdim x = 1)
    (cp : Compatible (Cell.single (model c).sft)) {n : Type} [DecidableEq n] [Fintype n]
    (m : Marking H n (Cell.single (model c).sft) 1) (lat : m.Lattice)
    (e : n ≃ FrameLabels d)
    (γ : ∀ s, GeometricLoop (Cell.singleMap (incl c 1)) m s)
    (t : ∀ s, SFT.Cart (Sp.map (H.eval s)) (γ s).Y (patch c 1))
    (ht : ∀ s, (γ s).v = Cell.Along.singleCart (t s))

/-- Both sets of adjoints use the same coordinate derivative and
the same affine chart for the integration. -/
def Lifted.marked : MarkedPlane H n where
  X := (model c).sft
  V := patch c 1
  smooth := smooth_open c _
  hd := dimension_open c dim _
  j := incl c 1
  compat := cp
  m := m
  lattice := lat
  x := ratio c 1 2
  y := ratio c 1 0
  p := patchEval c 1 (pderiv 0 (form c))
  q := -patchEval c 1 (pderiv 2 (form c))
  A k := affineScalar c N (e k)
  cop := g.cop
  w := g.w
  hx := g.first
  hy := g.second
  z k := L.z (e k)
  hz k := L.hz (e k)
  loops := γ
  cart := t
  projection := ht

local notation "plane" => Lifted.marked c N g L dim cp m lat e γ t ht

include hd dim in
private theorem Lifted.rankAt (s : H.Mark)
    (good : goodInfinity (MvPolynomial.map (H.eval s) (form c)) d)
    {Y : SchFT ℂ} (t : SFT.Cart (Sp.map (H.eval s)) Y (patch c 1)) :
    RankAt (B := H) (incl c 1) (fun i => L.z (e i)) s Y t := by
  have : IsAffine (patch c 1).X := patch_affine c 1
  obtain ⟨w, rep, hi⟩ := Lifted.representatives c N hd g L dim s good t
  exact ⟨IsAffine.of_isPullback t.pb, fun k => w (e k), fun k => rep (e k), hi.comp e e.injective⟩

include hd in
theorem Lifted.isUnit_marked [Comparison] (s : H.Mark)
    (good : goodInfinity (MvPolynomial.map (H.eval s) (form c)) d) :
    IsUnit ((plane).matrix s) :=
  rankAt_unit (plane) s (Lifted.rankAt c N hd g L dim e s good (t s))

/-- The regular columns, transported to the original index type. -/
def regularSet : Finset n :=
  Finset.univ.map ((Function.Embedding.inl).trans e.symm.toEmbedding)

omit [DecidableEq n] in
theorem regularSet_half : 2 * (regularSet e).card = Fintype.card n := by
  rw [regularSet, Finset.card_map, Finset.card_univ, Fintype.card_congr e]
  unfold FrameLabels
  rw [Fintype.card_sum, two_mul]

include hd in
theorem Lifted.regular (top : IsUnit (eval ![1, 0, 0] (form c)))
    (other : Generator c 2 1) (s : H.Mark) (k : n) (hk : k ∈ regularSet e) :
    Nonempty ((plane).Extension s k) := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hk
  have : Smooth (plane).X.π := inferInstanceAs (Smooth (model c).sft.π)
  have : IsProjective (plane).X.π := inferInstanceAs (IsProjective (model c).π)
  refine MarkedPlane.extension_on_cover (plane) dim (j := incl c 2) (a := toZ c)
    (b := toX c) (patch_excision c top) (overlap_pullback c) _
    (otherScalar c N (.inl i) • other.w) ?_ s
  change Column.restrictForm (toZ c)
    (affineScalar c N (e (e.symm (.inl i))) • g.w) = _
  rw [e.apply_symm_apply]
  exact low_regular c N hd g other i

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation
