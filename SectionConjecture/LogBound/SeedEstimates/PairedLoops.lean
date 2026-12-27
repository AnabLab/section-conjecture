import SectionConjecture.LogBound.SeedEstimates.MarkedPath
import SectionConjecture.LogBound.SeedEstimates.Calibrate

/-!
# Both traversals of the marked seed

Section 21 and [M, K.3]. Walk the same vertices in both directions.
At a vertex we invert the shear. Between vertices the reverse
transport is a separate rectangular step. Neither of the two
truncated matrices needs to be invertible.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates

noncomputable section

open OAI.Analysis.Harmonic OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Filter
open Presentation CAT Circuit VolumeComparison HodgeBounds
open HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Seating Arena SeedCompilation Transport ShearCalibration AnnularComparison
open Adapter Puiseux MovingGates SurfaceMetric
open scoped Grid Alphabet UpperHalfPlane

/-- Two labels at each vertex and on each directed edge. -/
structure Itinerary (M : Type) (m : ℕ) where
  hit : Bool → Fin (m+1) → M
  leg : Bool → Fin m → M

namespace Itinerary

variable {M N : Type} {X : Type*} [Monoid M] [Monoid N] {m : ℕ} {P : X → X → M → Prop}

/-- Products act from the right. The first shear of a traversal
is at the initial vertex in that direction. -/
def play (s : Itinerary M m) : Bool → M
  | false => ((List.finRange m).map fun i =>
      s.hit false i.succ * s.leg false i).reverse.prod * s.hit false 0
  | true => ((List.finRange m).map fun i =>
      s.hit true i.castSucc * s.leg true i).prod * s.hit true (Fin.last m)

private theorem forth (v : Fin (m+1) → X) (a : Fin m → M)
    (h : ∀ i, Trail P 2 (v i.castSucc) (v i.succ) (a i)) :
    Trail P (2*m) (v 0) (v (Fin.last m)) ((List.finRange m).map a).reverse.prod := by
  induction m with
  | zero => simpa using Trail.refl (P := P) 0 (v 0)
  | succ m ih =>
    have t := ih (fun i => v i.succ) (fun i => a i.succ)
      (fun i => by simpa only [Fin.castSucc_succ] using h i.succ)
    simpa only [List.finRange_succ, List.map_cons, List.map_map, List.reverse_cons,
      List.prod_append, List.prod_singleton, Function.comp_def, Fin.succ_last,
      Fin.castSucc_zero, Nat.mul_succ, add_comm 2] using (h 0).trans t

private theorem back (v : Fin (m+1) → X) (a : Fin m → M)
    (h : ∀ i, Trail P 2 (v i.succ) (v i.castSucc) (a i)) :
    Trail P (2*m) (v (Fin.last m)) (v 0) ((List.finRange m).map a).prod := by
  induction m with
  | zero => simpa using Trail.refl (P := P) 0 (v 0)
  | succ m ih =>
    have t := ih (fun i => v i.succ) (fun i => a i.succ)
      (fun i => by simpa only [Fin.castSucc_succ] using h i.succ)
    simpa only [List.finRange_succ, List.map_cons, List.map_map, List.prod_cons,
      Function.comp_def, Fin.succ_last, Fin.castSucc_zero, Nat.mul_succ] using t.trans (h 0)

/-- The two traversals have the same bound, even for the
one-vertex path. The states on either side of a shear can differ. -/
theorem trails (s : Itinerary M m) {L : ℕ} {x : X}
    (p q : Fin (m+1) → X) (start : p 0 = x) (stop : q (Fin.last m) = x)
    (bound : 2*m+1 ≤ L)
    (up : ∀ i, P (p i) (q i) (s.hit false i))
    (down : ∀ i, P (q i) (p i) (s.hit true i))
    (out : ∀ i : Fin m, P (q i.castSucc) (p i.succ) (s.leg false i))
    (ret : ∀ i : Fin m, P (p i.succ) (q i.castSucc) (s.leg true i))
    (rev : Bool) : Trail P L x x (s.play rev) := by
  cases rev
  · have t := forth q (fun i => s.hit false i.succ * s.leg false i)
      (fun i => (Trail.single (out i)).tail (up i.succ))
    simpa only [play, start, stop] using ((t.head (up 0)).mono bound)
  · have t := back p (fun i => s.hit true i.castSucc * s.leg true i)
      (fun i => (Trail.single (ret i)).tail (down i.castSucc))
    simpa only [play, start, stop] using ((t.head (down (Fin.last m))).mono bound)

/-- Compare at each step, allowing the length of the target
itinerary to be specified separately on each page. -/
theorem play_map (s : Itinerary M m) {l : ℕ} (t : Itinerary N l)
    (f : M →* N) (h : m = l)
    (hit : ∀ b j, f (s.hit b j) = t.hit b (Fin.cast (congrArg Nat.succ h) j))
    (leg : ∀ b j, f (s.leg b j) = t.leg b (Fin.cast h j))
    (rev : Bool) : f (s.play rev) = t.play rev := by
  subst l
  cases rev <;> simp only [play, map_mul, map_list_prod, List.map_reverse, List.map_map,
    Function.comp_def, hit, leg, Fin.cast_refl, id_eq]

end Itinerary

section Routes

variable [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {η : ℝ} {t : Therm} {D ε : ℝ}
    {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]

/-- The same field and lift endpoints are used for both cuts.
The written matrices themselves require separate witnesses. -/
structure Crossing (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (η : ℝ) (t : Therm) (D ε : ℝ)
    (x y : F.A (X × X)) where
  U : TopologicalSpace.Opens ℂ
  p : ℍ → U
  ρ : deck p →* Equiv.Perm (X × X)
  f : ℍ → F.A (X × X)
  a : ℍ
  b : ℍ
  source : f a = x
  target : f b = y
  oval : Oval t F.k D ε p ρ f
  edge : Edges U (p a) (p b) D F.k
  op : Bool → LoopOperators F η X X
  out : Leg F η p ρ a b D (op false)
  ret : Leg F η p ρ b a D (op true)

/-- A closed path at a prescribed pair of states. Its geometry
and shears are fixed through all replicas and cloud indices. -/
structure CircuitPath (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    (η : ℝ) (t : Therm) (D ε : ℝ)
    (L : ℕ) (x z : F.A X) where
  m : ℕ
  bound : 2*m+1 ≤ L
  before : Fin (m+1) → F.A (X × X)
  after : Fin (m+1) → F.A (X × X)
  start : before 0 = x ⊠ z
  stop : after (Fin.last m) = x ⊠ z
  shear : Fin (m+1) → Equiv.Perm (X × X)
  move : ∀ j, Last t D (before j) (after j) (shear j)
  cut : ∀ j : Fin m, Crossing F η t D ε (after j.castSucc) (before j.succ)

namespace CircuitPath

variable {L : ℕ} {x z : F.A X} (c : CircuitPath F η t D ε L x z)

/-- Reverse only the permutation labels by inversion. -/
def legs : Itinerary (LoopOperators F η X X) c.m where
  hit b i := beatPerm F η (if b then (c.shear i)⁻¹ else c.shear i)
  leg b i := (c.cut i).op b

variable [OriginalSpaceLaws]

theorem trails (rev : Bool) :
    Trail (Lane F η t D ε) L (x ⊠ z) (x ⊠ z) (c.legs.play rev) := by
  refine c.legs.trails (P := Lane F η t D ε) c.before c.after c.start c.stop c.bound
    ?_ ?_ ?_ ?_ rev
  · intro i
    exact Lane.last (η := η) (ε := ε) (c.move i)
  · intro i
    exact Lane.last (η := η) (ε := ε) (c.move i).symm
  · intro i
    let u := c.cut i
    have h := Lane.step (F := F) u.oval u.edge u.out
    rw [u.source, u.target] at h
    exact h
  · intro i
    let u := c.cut i
    have e : Edges u.U (u.p u.b) (u.p u.a) D F.k :=
      ⟨u.edge.right, u.edge.left, u.edge.ball_right, u.edge.ball_left,
        by rw [dist_comm]; exact u.edge.sep⟩
    have h := Lane.step (F := F) u.oval e u.ret
    rw [u.source, u.target] at h
    exact h

end CircuitPath

/-- Read a whole product on one page, in arithmetic labels. -/
def onPage (F : ThermalInput) (η : ℝ) (σ : Equiv.Perm X) (n : ℕ) (i : F.ι) :
    LoopOperators F η X X →* Beat (pageLen F.B n i) (parts F η n i) X X where
  toFun A := backbeat σ (A n i)
  map_one' := map_one (backbeat (Y := X) (l := pageLen F.B n i) (d := parts F η n i) σ)
  map_mul' A B := map_mul (backbeat σ) (A n i) (B n i)

/-- The arithmetic permutation gives the nonzero column in
each row, whereas a Betti permutation transports columns. The
main relabelling acts identically on both mode sectors. -/
def arithmeticShear (l : ℕ) (σ : Equiv.Perm X) (s : Equiv.Perm (X × X)) :
    Equiv.Perm (Joint l X X) :=
  let e := σ.prodCongr (Equiv.refl X)
  pageBoth id (e⁻¹ * s⁻¹ * e) l

omit [AddCommGroup X] in
theorem arithmeticShear_inv (l : ℕ) (σ : Equiv.Perm X) (s : Equiv.Perm (X × X)) :
    arithmeticShear l σ s⁻¹ = (arithmeticShear l σ s)⁻¹ := by
  simp only [arithmeticShear, ← pageBoth_inv, mul_inv_rev, inv_inv, mul_assoc]

omit [AddCommGroup X] in
theorem onPage_shear (F : ThermalInput) (η : ℝ) (σ : Equiv.Perm X)
    (n : ℕ) (i : F.ι) (s : Equiv.Perm (X × X)) :
    onPage F η σ n i (beatPerm F η s) =
      shearMat (parts F η n i) (arithmeticShear (pageLen F.B n i) σ s) := by
  let e := margin (l := pageLen F.B n i) (d := parts F η n i) (Y := X) σ
  let S := thump (l := pageLen F.B n i) (d := parts F η n i) s
  ext j k
  change S.pmat ℂ (e j) (e k) = (e⁻¹ * S * e).pmat ℂ j k
  rw [OAI.Analysis.PermutationMatrix.pmat_apply, OAI.Analysis.PermutationMatrix.pmat_apply]
  simp only [Equiv.Perm.mul_def, Equiv.Perm.inv_def, Equiv.trans_apply,
    Equiv.eq_symm_apply, Equiv.symm_apply_eq]

end Routes

namespace CircuitPath

variable [Digit] {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {η : ℝ} {t : Therm} {D ε : ℝ}
    {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X]
    {L : ℕ} {x z : F.A X} (c : CircuitPath F η t D ε L x z)
    {P : Pool} {o : Extras} {d : ℕ}
    (σ : Equiv.Perm X) (n : ℕ) (i : F.ι)
    (y : MarkedPath P o d (Joint (pageLen F.B n i) X X))
    (C : qbar →+* ℂ) (γ : Fin (y.n+1) → (y.M.F.A →+* ℂ))

local notation "modes" => parts F η n i

/-- Local comparisons before multiplying any matrices. The
length of the marked path is checked only on selected pages. -/
structure Matches : Prop where
  length : c.m = y.n
  labels (j : Fin (c.m+1)) : arithmeticShear (pageLen F.B n i) σ (c.shear j) =
    y.shear (Fin.cast (congrArg Nat.succ length) j)
  out (j : Fin c.m) : onPage F η σ n i ((c.cut j).op false) =
    step C y.ρ modes (y.C * modes)
      (γ (Fin.cast length j).castSucc) (γ (Fin.cast length j).succ)
  ret (j : Fin c.m) : onPage F η σ n i ((c.cut j).op true) =
    step C y.ρ modes (y.C * modes)
      (γ (Fin.cast length j).succ) (γ (Fin.cast length j).castSucc)

/-- Exact equality as units, including for singular rectangular
steps. No comparison of the completed products is an input. -/
theorem render_eq (h : c.Matches σ n i y C γ) :
    render σ (fun rev => c.legs.play rev n i) =
      gate C y.ρ modes (y.C * modes) y.shear γ := by
  let a : Itinerary (Beat (pageLen F.B n i) modes X X) y.n :=
    { hit := fun b j => shearMat modes (if b then (y.shear j)⁻¹ else y.shear j)
      leg := fun b j => if b then step C y.ρ modes (y.C * modes) (γ j.succ) (γ j.castSucc)
        else step C y.ρ modes (y.C * modes) (γ j.castSucc) (γ j.succ) }
  have comp : ∀ rev, onPage F η σ n i (c.legs.play rev) = a.play rev := by
    apply c.legs.play_map a _ h.length
    · intro b j
      cases b <;> simp only [legs, a, Bool.false_eq_true, ↓reduceIte, onPage_shear,
        arithmeticShear_inv, h.labels]
    · intro b j
      cases b
      · exact h.out j
      · exact h.ret j
  exact congrArg₂ CompositeHeights.double (comp false) (comp true)

end CircuitPath

section Endpoint

variable [Digit] [OriginalSpaceLaws] [Arena.Facts] {A : Arena}
    {X : Type} [PeriodBounds.Alphabet X] [AddCommGroup X] {t : Therm} {J : ℝ}

omit [OriginalSpaceLaws] in
/-- Translate from the lower temperature to zero before
applying the common seed shift, in the actual arithmetic labels. -/
theorem thaw_debut (G : Glow A) (hJ : 0 ≤ J) (σ : X ≃+ X)
    {x : A X} (hx : Caps t.l t.u x) :
    thaw G J (run σ.symm.toEquiv (A.shift x (-t.l))) =
      run σ.symm.toEquiv (debut G t J x) := by
  have hc : Caps 0 t.width (A.shift x (-t.l)) := by
    simpa only [add_neg_cancel, Therm.width, sub_eq_add_neg] using hx.shift (-t.l)
  rw [thaw_run G σ.symm hJ hc, thaw, debut, A.shift_shift, add_comm (-t.l), sub_eq_add_neg]

variable {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {η D ε : ℝ} {L : ℕ} {x z : F.A X}

/-- Capping the input to the first shear controls both registers. -/
theorem CircuitPath.caps (c : CircuitPath F η t D ε L x z) :
    Caps t.l t.u x ∧ Caps t.l t.u z := by
  have e := (c.move 0).capsX
  rw [c.start] at e
  exact (Arena.caps_pack ..).mp e

end Endpoint

attribute [local instance] instAddCommGroupXRegister instAddCommGroupLRegister
  instAddCommGroupHRegister instAlphabetLRegister instAlphabetHRegister

variable [OriginalSpaceLaws] [Arena.Facts] {k η : ℝ} {a : ThermalData k}
    {B : Type} [Fintype B] {ι : B → Type} [∀ z, Finite (ι z)]
    {N : ℕ} {R : B → ℕ → Type} {p : Plan R N}
    {K : Type} [Field K] [NumberField K] {ℓ : PrescribedBranch K}
    {σ : qbar →+* ℂ} {φ : K →+* qbar}
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}
    {song : Spin → BlockStates ι R a.c.fuel.A}
    {J T e δ D : ℝ} {temp : Therm} {L : ℕ} {P : Pool} {o : Extras} {d M : ℕ}
    {r : ∀ z, MarkedPath.Family P o d (band ι p z)} {z : B × Fin N}

local notation "span" => Transport.TensorBand.span
local notation "freq" => Transport.TensorBand.tone k η

/-- Input at a single phase. Move the block itself into place
at temperature zero. The endpoint tests are in the unshifted
metric. Only the step comparisons are eventual. -/
structure PairedPath (a : ThermalData k) (song : Spin → BlockStates ι R a.c.fuel.A)
    (η J : ℝ) (temp : Therm) (L : ℕ) (D e δ : ℝ) (z : B × Fin N)
    (path : MarkedPath.Family P o d (band ι p z)) {S : Bool → ℝ}
    (hr : MarkedPath.Converges path σ S) (θ : Spin) where
  x : a.c.fuel.A (p.M ι z)
  aux : a.c.fuel.A (p.M ι z)
  label : p.M ι z ≃+ p.M ι z
  seed : p.light ι z (song θ) = run label.symm.toEquiv (a.c.fuel.A.shift x (-temp.l))
  cost : ℝ
  lower : temp.width ^ 2 * (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0)) - cost) ≤ dist x (a.c.fuel.A.anchor _ temp.l) ^ 2
  upper : temp.width ^ 2 * (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0)) - cost) ≤ dist x (a.c.fuel.A.anchor _ temp.u) ^ 2
  energy : temp.width * (2 * J + temp.width) * cost ≤ (e/2)^2 * Real.log k
  near : dist aux (run (band ι p z).cut.symm (a.c.fuel.A.anchor _ temp.l ⊠
      a.c.fuel.A.anchor _ temp.u)) + carryCost (band ι p z).cut (J + temp.width) ≤
      e/5 * √(Real.log k)
  route : CircuitPath a.c.fuel η temp D (δ*η) L x aux
  marked (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U, route.Matches label.toEquiv n i
    (path (span n) i) σ (evalMarkings σ (P.tint S θ) (hr θ (span n) i))

/-- Use the two directed transports on the actual seed. Only
the sampled entries of the signal are needed, so a completion
elsewhere for the vertical slices causes no conflict. -/
theorem paired_loops {cost : ℝ} {w : (band ι p z).Signal}
    (h : P.TestedData o d k η σ φ ℓ M)
    (hr : MarkedPath.Converges (r z) σ ℓ.S)
    (hw : SignalAt a ℓ (σ.comp φ) ((pathMesh r).gates φ k η) z w cost)
    (hJ : 0 ≤ J) (hT : T = temp.width)
    (paths : ∀ θ, Nonempty (PairedPath a song η J temp L D e δ z (r z) hr θ)) :
    ∀ θ, ∃ u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z),
      Nonempty (CalibratedSides.Pair (register ℓ (σ.comp φ)
        ((pathMesh r).gates φ k η) I song J T z) θ temp L D e δ u) ∧
      ∀ n, ∀ᶠ i in a.c.pod.b.U, w θ (span n) i (freq n i) = (u n i).val := by
  subst T
  intro θ
  obtain ⟨q⟩ := paths θ
  let u : AverageRule a.c.fuel η (p.M ι z) (p.M ι z) :=
    fun n i => render q.label.toEquiv (fun rev => q.route.legs.play rev n i)
  have hc := q.route.caps
  refine ⟨u, ⟨⟨q.x, q.aux, q.label.toEquiv, q.cost, ⟨hc.1, q.lower, ?_⟩, q.energy,
    ?_, hc.2, q.near, q.route.legs.play, q.route.trails, fun _ => .of_forall fun _ => rfl⟩⟩, ?_⟩
  · have hwidth := (band ι p z).rack.width_low_high
    have hu := q.upper
    rw [← add_sub_cancel_right (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.low 0))) (width (AllReal (fun _ : Unit => ι z.1) →
      Word ((p.bin z).r.high 0))), ← hwidth] at hu
    exact hu
  · change thaw I.G J (p.light ι z (song θ)) = _
    rw [q.seed]
    exact thaw_debut I.G hJ q.label hc.1
  · intro n
    filter_upwards [q.marked n] with i hi
    rw [← hw.eval, (path_signal r a h z hr).eval]
    exact congrArg Units.val (q.route.render_eq q.label.toEquiv n i _ _ _ hi).symm

end

end SectionConjecture.LogBound.SeedEstimates
