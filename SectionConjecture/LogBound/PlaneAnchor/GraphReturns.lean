import SectionConjecture.LogBound.PlaneAnchor.NeckTests

/-!
# Return paths for the graph loops

C2 step 5. The tree and all other joining edges go from J to C.
A self-edge has both ends on C. Choose the exterior legs once, before
specifying the path in the tree cylinder. This retains the reference
arcs needed for the sweep and allows the two tree crossings at the
ends of the turn to have different winding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {O Y A : Type} [TopologicalSpace O] [TopologicalSpace Y] [TopologicalSpace A]

/-- An actual path lifted to one component of the reference exterior. -/
structure Leg (near : C(O, Y)) (ι : C(A, O)) (x y : Y) where
  arc : C(I, A)
  start : near (ι (arc 0)) = x
  stop : near (ι (arc 1)) = y

variable {near : C(O, Y)} {ι : C(A, O)} {x y : Y}

/-- Place a lifted reference arc in the smooth fibre. -/
def Leg.path (p : Leg near ι x y) : Path x y :=
  ⟨(near.comp ι).comp p.arc, p.start, p.stop⟩

/-- Each point of a placed arc remains in the common exterior. -/
theorem Leg.mem (p : Leg near ι x y) (t : I) : p.path t ∈ Set.range near :=
  ⟨ι (p.arc t), rfl⟩

/-- Join any two seam points of the same exterior component. -/
theorem leg_exists [PathConnectedSpace A] (hx : x ∈ Set.range (near.comp ι))
    (hy : y ∈ Set.range (near.comp ι)) : Nonempty (Leg near ι x y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let p := PathConnectedSpace.somePath a b
  exact ⟨⟨p.toContinuousMap, congrArg (near.comp ι) p.source, congrArg (near.comp ι) p.target⟩⟩

variable {G OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace OC] [TopologicalSpace OJ]

/-- Locations of the two ends of each neck in the exterior cover. -/
structure Attachments (near : C(O, Y)) (neck : C(Option G × I × Circle, Y))
    (c : C(OC, O)) (j : C(OJ, O)) (join : G → Prop) : Prop where
  upper (i : Option G) (z : Circle) : collar neck i (1, z) ∈ Set.range (near.comp c)
  tree (z : Circle) : collar neck none (0, z) ∈ Set.range (near.comp j)
  joining (i : G) (h : join i) (z : Circle) :
    collar neck (some i) (0, z) ∈ Set.range (near.comp j)
  self (i : G) (h : ¬join i) (z : Circle) :
    collar neck (some i) (0, z) ∈ Set.range (near.comp c)

/-- The end angles of the non-tree crossing are `u,v`, those of the
forward tree crossing `a,b`. Only the joining case uses the tree. -/
inductive ReturnLegs (near : C(O, Y)) (neck : C(Option G × I × Circle, Y))
    (c : C(OC, O)) (j : C(OJ, O)) (join : G → Prop) (i : G) (u v a b : Circle) where
  | self (h : ¬join i)
      (p : Leg near c (collar neck (some i) (1, v)) (collar neck (some i) (0, u)))
  | joining (h : join i)
      (p : Leg near c (collar neck (some i) (1, v)) (collar neck none (1, b)))
      (q : Leg near j (collar neck none (0, a)) (collar neck (some i) (0, u)))

variable {neck : C(Option G × I × Circle, Y)} {c : C(OC, O)} {j : C(OJ, O)}
  {join : G → Prop} {i : G} {u v a b : Circle}

namespace ReturnLegs

/-- Concatenate in the order used by `tree_return`. -/
def back (D : ReturnLegs near neck c j join i u v a b)
    (r : Path ((0 : I), a) ((1 : I), b)) :
    Path (collar neck (some i) (1, v)) (collar neck (some i) (0, u)) :=
  match D with
  | .self _ p => p.path
  | .joining _ p q => (p.path.trans (r.map (collar neck none).continuous).symm).trans q.path

/-- The first conclusion is the return-path input to `Test.graph`.
The second records the signed contribution through the tree neck. -/
theorem back_spec [DecidablePred join] (D : ReturnLegs near neck c j join i u v a b)
    (r : Path ((0 : I), a) ((1 : I), b)) :
    (∀ t, D.back r t ∈ returnSet near neck) ∧
      ∀ T : Test near neck none, pathEval (D.back r) T.c = -(if join i then 1 else 0 : ℤ) := by
  cases D with
  | self h p =>
    refine ⟨fun t => Or.inl (p.mem t), ?_⟩
    intro T
    rw [ite_eq_right h, neg_zero]
    exact T.away p.path fun t => Or.inl (p.mem t)
  | joining h p q =>
    rw [ite_eq_left h]
    exact tree_return r p.path q.path p.mem q.mem

end ReturnLegs

variable [PathConnectedSpace OC] [PathConnectedSpace OJ]

/-- Choose reference arcs independently of the paths in the annuli. -/
theorem Attachments.returns (D : Attachments near neck c j join)
    (i : G) (u v a b : Circle) : Nonempty (ReturnLegs near neck c j join i u v a b) := by
  by_cases h : join i
  · obtain ⟨p⟩ := leg_exists (D.upper (some i) v) (D.upper none b)
    obtain ⟨q⟩ := leg_exists (D.tree a) (D.joining i h u)
    exact ⟨.joining h p q⟩
  · obtain ⟨p⟩ := leg_exists (D.upper (some i) v) (D.self i h u)
    exact ⟨.self h p⟩

/-- The tree joins the two exterior components. Every point in a neck
can reach its upper seam along a radial path at its own angle. -/
theorem Attachments.pathConnected (D : Attachments near neck c j join)
    (hO : ∀ o, o ∈ Set.range c ∨ o ∈ Set.range j)
    (hY : ∀ y, y ∈ Set.range near ∨ y ∈ Set.range neck) : PathConnectedSpace Y := by
  let base := collar neck none (1, 1)
  have tree : Path base (collar neck none (0, 1)) :=
    ((crossing (.const I 1)).map (collar neck none).continuous).symm
  have reach (w : Y) : Joined base w := by
    rcases hY w with ⟨o, rfl⟩ | ⟨⟨i, t, z⟩, rfl⟩
    · rcases hO o with ⟨u, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨p⟩ := leg_exists (D.upper none 1)
          (show near (c u) ∈ Set.range (near.comp c) from ⟨u, rfl⟩)
        exact ⟨p.path⟩
      · obtain ⟨p⟩ := leg_exists (D.tree 1)
          (show near (j v) ∈ Set.range (near.comp j) from ⟨v, rfl⟩)
        exact ⟨tree.trans p.path⟩
    · obtain ⟨p⟩ := leg_exists (D.upper none 1) (D.upper i z)
      let : ContractibleSpace I := contractible_interval
      let q := (PathConnectedSpace.somePath (1 : I) t).prod (Path.refl z)
      exact ⟨p.path.trans (q.map (collar neck i).continuous)⟩
  exact ⟨⟨base⟩, fun x y => (reach x).symm.trans (reach y)⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks
