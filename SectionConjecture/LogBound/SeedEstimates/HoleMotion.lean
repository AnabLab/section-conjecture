import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Connected.LocallyPathConnected
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CocycleAction.PunctureMotion

/-!
# Moving all punctures while fixing the auxiliary point

For trmark 164–182, apply the motion of a labelled configuration to
the holes and the auxiliary section together, as in OAI SquareLift.
Apply all projections to a single homotopy in the ordered line.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.HoleMotion

open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.CocycleAction
open scoped unitInterval

variable {A : Type} [Fintype A] {T : Type} [TopologicalSpace T]
variable (p : T → A → ℂ) (cont : ∀ i, Continuous fun t => p t i)
    (sep : ∀ t, Function.Injective (p t)) (away : ∀ t i, (1 : ℂ) ≠ p t i)

/-- The total space of the punctured fibres. -/
def Region (p : T → A → ℂ) := {z : T × ℂ | ∀ i, z.2 ≠ p z.1 i}

variable {X : Type} [TopologicalSpace X] {o : X}

/-- Project a vertical loop. Every projection has the same value on
the auxiliary section over all fibres. -/
def read (f : C(↥(Region p), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o)
    (x : T) (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ p x i) : Path o o where
  toFun t := f ⟨(x,w t),hw t⟩
  continuous_toFun := f.continuous.comp ((continuous_const.prodMk w.continuous).subtype_mk _)
  source' := by
    have h : ((x,(1 : ℂ)) : T × ℂ) ∈ Region p := by rw [← w.source]; exact hw 0
    refine Eq.trans ?_ (hf x h)
    exact congrArg f (Subtype.ext (Prod.ext rfl w.source))
  target' := by
    have h : ((x,(1 : ℂ)) : T × ℂ) ∈ Region p := by rw [← w.target]; exact hw 1
    refine Eq.trans ?_ (hf x h)
    exact congrArg f (Subtype.ext (Prod.ext rfl w.target))

include cont sep away in
/-- A loop in one fibre gives a loop in any other fibre. The same
destination loop works simultaneously for every continuous projection
constant on the section. No bound on the size of the base is used. -/
theorem carry [LocallyPathConnectedSpace T] [PreconnectedSpace T] (o : X)
    (x y : T) (w : Path (1 : ℂ) 1) (hw : ∀ t i, w t ≠ p x i) :
    ∃ (v : Path (1 : ℂ) 1) (hv : ∀ t i, v t ≠ p y i),
      ∀ (f : C(↥(Region p), X)) (hf : ∀ z, ∀ h, f ⟨(z,1),h⟩ = o),
        (read p f hf x w hw).Homotopic (read p f hf y v hv) := by
  have : ConnectedSpace T := ⟨⟨x⟩⟩
  have : PathConnectedSpace T := .of_locallyPathConnectedSpace
  let a := PathConnectedSpace.somePath x y
  let g (b : Box) (i : Option A) := i.elim (1 : ℂ) (p (a b.1))
  have cg : Continuous g := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_const
    · exact (cont i).comp (a.continuous.comp continuous_fst)
  have inj (b) : Function.Injective (g b) := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact (away _ _ h).elim
    · exact (away _ _ h.symm).elim
    · exact congrArg some (sep _ h)
  obtain ⟨M,m,initial,_⟩ := move g cg inj
  let u (b : Box) := M.e b (w b.2)
  have cu : Continuous u := M.cont continuous_id (w.continuous.comp continuous_snd)
  have h (b : I × I) (i : A) : u b ≠ p (a b.1) i := by
    intro he
    have eq := (M.e b).injective (he.trans (m b.1 b.2 (some i)).symm)
    change w b.2 = p (a 0) i at eq
    rw [a.source] at eq
    exact hw b.2 i eq
  have endpt (s t : I) (ht : w t = 1) : u (s,t) = 1 := by
    change M.e (s,t) (w t) = 1
    rw [ht]
    exact m s t none
  let v : Path (1 : ℂ) 1 :=
    ⟨⟨fun t => u (1,t), cu.comp (continuous_const.prodMk continuous_id)⟩,
      endpt 1 0 w.source, endpt 1 1 w.target⟩
  have hv (t : I) (i : A) : v t ≠ p y i := by
    have he := h (1,t) i
    change u (1,t) ≠ p (a 1) i at he
    rwa [a.target] at he
  let L : C(I × I, ↥(Region p)) :=
    ⟨fun b => ⟨(a b.1,u b),h b⟩, ((a.continuous.comp continuous_fst).prodMk cu).subtype_mk _⟩
  refine ⟨v, hv, fun f hf => ⟨{
    toContinuousMap := f.comp L
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩⟩
  · intro t
    apply congrArg f
    apply Subtype.ext
    exact Prod.ext a.source (initial t (w t))
  · intro t
    exact congrArg f (Subtype.ext (Prod.ext a.target rfl))
  · intro s t ht
    have wt : w t = 1 := by
      rcases ht with rfl | ht
      · exact w.source
      · rw [Set.mem_singleton_iff.mp ht, w.target]
    have hu := endpt s t wt
    have he : (a s,(1 : ℂ)) ∈ Region p := by rw [← hu]; exact h (s,t)
    have hw' : (x,(1 : ℂ)) ∈ Region p := by rw [← wt]; exact hw t
    refine Eq.trans ?_ ((hf _ he).trans ((hf _ hw').symm.trans ?_))
    · exact congrArg f (Subtype.ext (Prod.ext rfl hu))
    · exact congrArg f (Subtype.ext (Prod.ext rfl wt.symm))

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.HoleMotion
