import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Testing the non-tree necks of the smooth fibre

Fix one annulus at a time. Its closed exterior contains the common exterior
and all the other annuli, including the tree annulus. The integral cocycle
for this individual collar reads the last column block in the intersection
matrix. Base paths are arbitrary and the return paths need only stay in the
union of the common exterior and the tree annulus.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {E O Y : Type} [TopologicalSpace E] [TopologicalSpace O] [TopologicalSpace Y]

/-- The closed collar of one waist. -/
def collar (neck : C(E × I × Circle, Y)) (i : E) : C(I × Circle, Y) :=
  ⟨fun r => neck (i, r), by fun_prop⟩

/-- All the pieces except the interior of the selected collar. -/
def outside (near : C(O, Y)) (neck : C(E × I × Circle, Y)) (i : E) : Set Y :=
  Set.range near ∪ ⋃ j : {j : E // j ≠ i}, Set.range (collar neck j.val)

variable {near : C(O, Y)} {neck : C(E × I × Circle, Y)} {i j : E}

/-- Each unselected collar belongs to this exterior. -/
theorem other_subset (near : C(O, Y)) (neck : C(E × I × Circle, Y)) (h : j ≠ i) :
    Set.range (collar neck j) ⊆ outside near neck i :=
  fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨⟨j, h⟩, hy⟩)

/-- A crossing can carry arbitrary angular data, including the phase of
the gluing map. Its interval coordinate is the path parameter itself. -/
def crossing (z : C(I, Circle)) : Path ((0 : I), z 0) ((1 : I), z 1) :=
  ⟨⟨fun t => (t, z t), by fun_prop⟩, rfl, rfl⟩

/-- A literal single crossing of every waist in this neck. -/
theorem crossing_mem_iff (hn : Function.Injective neck) (i j : E) (z : C(I, Circle)) (t u : I) :
    ((crossing z).map (collar neck i).continuous) t ∈
      Set.range (fun a : Circle => neck (j, u, a)) ↔ i = j ∧ t = u := by
  constructor
  · rintro ⟨a, ha⟩
    have h := hn (show neck (j, u, a) = neck (i, t, z t) from ha)
    exact ⟨(congrArg Prod.fst h).symm, (congrArg (fun r => r.2.1) h).symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨z t, rfl⟩

/-- One copy of the geometric hypotheses for the transverse character,
from the simultaneous closed cover and its seam. -/
theorem collar_data [Finite E] [CompactSpace O] [T2Space Y]
    (hn : Function.Injective neck)
    (hy : ∀ y, y ∈ Set.range near ∨ y ∈ Set.range neck)
    (seam : ∀ r, neck r ∈ Set.range near ↔ r.2.1 = 0 ∨ r.2.1 = 1) (i : E) :
    Function.Injective (collar neck i) ∧ IsClosed (outside near neck i) ∧
      (∀ y, y ∈ outside near neck i ∨ y ∈ Set.range (collar neck i)) ∧
      ∀ r, collar neck i r ∈ outside near neck i ↔ r.1 = 0 ∨ r.1 = 1 := by
  refine ⟨fun r s h => congrArg Prod.snd (hn (show neck (i, r) = neck (i, s) from h)),
    (isCompact_range near.continuous).isClosed.union ?_, ?_, ?_⟩
  · exact isClosed_iUnion_of_finite fun j =>
      (isCompact_range (collar neck j.val).continuous).isClosed
  · intro y
    rcases hy y with h | ⟨⟨j, r⟩, rfl⟩
    · exact Or.inl (Or.inl h)
    by_cases h : j = i
    · subst j
      exact Or.inr ⟨r, rfl⟩
    exact Or.inl (other_subset near neck h ⟨r, rfl⟩)
  · intro r
    refine ⟨?_, fun h => Or.inl ((seam (i, r)).mpr h)⟩
    rintro (h | h)
    · exact (seam (i, r)).mp h
    obtain ⟨j, s, hs⟩ := Set.mem_iUnion.mp h
    have h := hn (show neck (j.val, s) = neck (i, r) from hs)
    exact (j.property (congrArg Prod.fst h)).elim

/-- Given a transverse cocycle, retain its edge condition from the same
individual collar. The three cocycle fields are the collar character output. -/
structure Test (near : C(O, Y)) (neck : C(E × I × Circle, Y)) (i : E) where
  c : (cochain ℤ Y).E 1
  cycle : (cochain ℤ Y).Cycle c
  away : ∀ ⦃x y : Y⦄ (p : Path x y), (∀ t, p t ∈ outside near neck i) → pathEval p c = 0
  across : ∀ ⦃x y : Y⦄ (p : Path x y),
    x ∈ outside near neck i → y ∈ outside near neck i →
    ∀ r : C(I, I × Circle), (∀ t, collar neck i (r t) = p t) →
      ((pathEval p c : ℤ) : ℝ) = ((r 1).1 : ℝ) - ((r 0).1 : ℝ)
  edge : ∀ r, collar neck i r ∈ outside near neck i ↔ r.1 = 0 ∨ r.1 = 1

namespace Test

variable (T : Test near neck i) {x y : Y}

/-- The integral graph-coordinate character at any common base point. -/
def χ (x : Y) : Additive (FundamentalGroup Y x) →+ ℤ :=
  character x ((cochain ℤ Y).cl T.c)

include T in
/-- Paths in the closed exterior miss every interior waist of this neck. -/
theorem misses {t : I} (ht : 0 < t) (ht' : t < 1) (hy : y ∈ outside near neck i) :
    y ∉ Set.range (fun a : Circle => neck (i, t, a)) := by
  rintro ⟨a, rfl⟩
  exact ((T.edge (t, a)).mp hy).elim (ne_of_gt ht) (ne_of_lt ht')

/-- No restriction on the path used to base a loop. -/
theorem based (a : Path x y) (p : Path y y) :
    T.χ x (loopClass ((a.trans p).trans a.symm)) = pathEval p T.c := by
  rw [χ, character_class, loopValue_conj, loopValue_cl _ T.cycle]

/-- Component loops lie in the common exterior. -/
theorem component (a : Path x y) (p : Path y y) (hp : ∀ t, p t ∈ Set.range near) :
    T.χ x (loopClass ((a.trans p).trans a.symm)) = 0 := by
  rw [T.based]
  exact T.away p fun t => Or.inl (hp t)

/-- Even on the selected collar, every loop has zero transverse reading.
Join it to the lower seam inside the cylinder, apply the endpoint formula
to the resulting loop and cancel the two joining paths. -/
theorem collar_loop (j : E) {r : I × Circle} (p : Path r r) :
    pathEval (p.map (collar neck j).continuous) T.c = 0 := by
  by_cases h : j = i
  · subst j
    let : ContractibleSpace I := contractible_interval
    let a : Path (0, r.2) r :=
      (PathConnectedSpace.somePath (0 : I) r.1).prod (Path.refl r.2)
    let q := (a.trans p).trans a.symm
    have he := (T.edge (0, r.2)).mpr (Or.inl rfl)
    have hv := T.across (q.map (collar neck i).continuous) he he q.toContinuousMap (fun _ => rfl)
    change ((pathEval (q.map (collar neck i).continuous) T.c : ℤ) : ℝ) =
      ((q 1).1 : ℝ) - ((q 0).1 : ℝ) at hv
    rw [q.target, q.source, sub_self] at hv
    have hz : pathEval (q.map (collar neck i).continuous) T.c = 0 := by exact_mod_cast hv
    unfold q at hz
    rw [Path.map_trans, Path.map_trans, ← Path.map_symm, ← loopValue_cl _ T.cycle,
      loopValue_conj, loopValue_cl _ T.cycle] at hz
    exact hz
  exact T.away _ fun t => other_subset near neck h ⟨p t, rfl⟩

/-- A waist at any interior radius, with arbitrary angular winding. -/
theorem waist (j : E) (t : I) {z : Circle} (p : Path z z)
    (a : Path x (collar neck j (t, z))) :
    T.χ x (loopClass ((a.trans (((Path.refl t).prod p).map (collar neck j).continuous)).trans
      a.symm)) = 0 := by
  rw [T.based]
  exact T.collar_loop j _

/-- The orientation is from the lower seam to the upper seam. -/
theorem forward {u v : Circle} (p : Path ((0 : I), u) ((1 : I), v)) :
    pathEval (p.map (collar neck i).continuous) T.c = 1 := by
  have hv := T.across (p.map (collar neck i).continuous)
    ((T.edge (0, u)).mpr (Or.inl rfl)) ((T.edge (1, v)).mpr (Or.inr rfl))
    p.toContinuousMap (fun _ => rfl)
  change ((pathEval (p.map (collar neck i).continuous) T.c : ℤ) : ℝ) =
    ((p 1).1 : ℝ) - ((p 0).1 : ℝ) at hv
  rw [p.target, p.source] at hv
  change ((pathEval (p.map (collar neck i).continuous) T.c : ℤ) : ℝ) = 1 - 0 at hv
  rw [sub_zero] at hv
  exact_mod_cast hv

end Test

variable {G : Type} [TopologicalSpace (Option G)]

/-- One tree edge, denoted by none. A self-edge can return entirely in the
common exterior. A joining edge may also use the tree collar. -/
def returnSet (near : C(O, Y)) (neck : C(Option G × I × Circle, Y)) : Set Y :=
  Set.range near ∪ Set.range (collar neck none)

/-- Return paths miss the interior of every non-tree collar. -/
theorem returnSet_subset (near : C(O, Y)) (neck : C(Option G × I × Circle, Y)) (j : G) :
    returnSet near neck ⊆ outside near neck (some j) :=
  Set.union_subset (fun _ h => Or.inl h) (other_subset near neck (show none ≠ some j by simp))

/-- For a joining edge the return path consists of exterior segments
before and after a reversed crossing of the tree collar. In addition to
avoiding all non-tree collars, it reads minus one in the tree coordinate. -/
theorem tree_return {neck : C(Option G × I × Circle, Y)} {x y : Y} {u v : Circle}
    (r : Path ((0 : I), u) ((1 : I), v))
    (p : Path x (collar neck none (1, v))) (q : Path (collar neck none (0, u)) y)
    (hp : ∀ t, p t ∈ Set.range near) (hq : ∀ t, q t ∈ Set.range near) :
    let back := (p.trans (r.map (collar neck none).continuous).symm).trans q
    (∀ t, back t ∈ returnSet near neck) ∧
      ∀ T : Test near neck none, pathEval back T.c = -1 := by
  dsimp only
  constructor
  · have hr : ∀ t, (r.map (collar neck none).continuous).symm t ∈ returnSet near neck :=
      fun t => Or.inr ⟨r (unitInterval.symm t), rfl⟩
    intro t
    rw [Path.trans_apply]
    split
    · rw [Path.trans_apply]
      split
      · exact Or.inl (hp _)
      · exact hr _
    · exact Or.inl (hq _)
  · intro T
    rw [pathEval_trans T.cycle, pathEval_trans T.cycle, pathEval_symm T.cycle,
      T.away p (fun t => Or.inl (hp t)), T.away q (fun t => Or.inl (hq t)),
      T.forward, zero_add, add_zero]

/-- For a non-tree test, the physical graph lifts give the identity block.
No condition is imposed on intersections between their return paths. -/
theorem Test.graph [DecidableEq G] {neck : C(Option G × I × Circle, Y)} {i j : G}
    (T : Test near neck (some j)) {u v : Circle}
    (p : Path ((0 : I), u) ((1 : I), v))
    (back : Path (collar neck (some i) (1, v)) (collar neck (some i) (0, u)))
    (hb : ∀ t, back t ∈ returnSet near neck) {x : Y}
    (a : Path x (collar neck (some i) (0, u))) :
    T.χ x (loopClass ((a.trans ((p.map (collar neck (some i)).continuous).trans back)).trans
      a.symm)) = if i = j then 1 else 0 := by
  have hback : pathEval back T.c = 0 := by
    exact T.away back fun t => returnSet_subset near neck j (hb t)
  rw [T.based, pathEval_trans T.cycle, hback, add_zero]
  by_cases h : i = j
  · rw [ite_eq_left h]
    subst i
    exact T.forward p
  · rw [ite_eq_right h]
    have hne : some i ≠ some j := fun h' => h (Option.some.inj h')
    exact T.away _ fun t => other_subset near neck hne ⟨p t, rfl⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
