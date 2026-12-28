import SectionConjecture.LogBound.TraceCharts.OneOrbit

/-!
# The frames of the joint cover over the spread

Trmark 189–220, the base of the continuation in item (c) of the H instruction (#2120). The text
takes the frame covers over the connected spread `U′`. The joint algebra `AtOrder.joint` lives
over the translated cover `C.P.Cover B.ring`, the pullback of the spread with all its components.
Its rooms, however, only use the spread: the central map of the room of a vertex is `toSpread`
on the seed base and `X ↦ 0`, and it needs the differences of the vertex and the other holes of
its line to be units. So the rooms are defined over the spread with these finitely many
differences inverted:

* `AtSpread.vertexCond`: the product of all these differences, a function on the spread;
* `AtSpread.W`: the spread localized at it. It is a domain, hence connected, when the
  translated cover is nonzero (`AtSpread.isDomain`);
* `AtSpread.sheet`, `AtSpread.T`: the central fibres of the rooms over `W`, and their product
  over `W`, finite étale over `W`;
* `AtSpread.toJoint`: the map of `T` into the joint algebra, by the change of base of each sheet
  (`SheetAlgebras.sheetMap`) and of the tensor product (`PiBase.map`);
* `AtSpread.jointSpread`: the frames over the spread (`SeedLines.JointSpread`) of the actual
  joint cover.

So the incidences read in the room of one vertex are read through the spread by construction
(`SpreadIncidence.ofRoom`), and `JointDiagram.oneOrbit_ofIncidences` applies to them.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open scoped TensorProduct

/-! ### Changing the base of a sheet -/

namespace SheetAlgebras

variable {A G E E' : Type} [CommRing A] [Group G] [CommRing E] [CommRing E']
  {C : PuncturedLineData A} {c : A} {F : Torsor C.B G} {e : ℕ+} (r : Room c F e)
  {base : A →+* E} {base' : A →+* E'} (h : ClearOver C c base) (h' : ClearOver C c base')
  (ω : E →+* E') (hω : ω.comp base = base')

include hω in
/-- The central maps are compatible with a change of base. -/
theorem comp_central : ω.comp (central r h) = central r h' := by
  subst hω
  refine central_unique r h' _ (Polynomial.ringHom_ext (fun x => ?_) ?_)
  · simp [central_algebraMap]
  · simp [central_algebraMap]

/-- **The change of base of a sheet** along `ω : E → E'`, which carries `base` to `base'`. -/
def sheetMap : Sheet r h →+* Sheet r h' :=
  letI := (central r h).toAlgebra
  letI := (central r h').toAlgebra
  let ωD : E →ₐ[r.D] E' :=
    { ω with commutes' := fun d => RingHom.congr_fun (comp_central r h h' ω hω) d }
  (Algebra.TensorProduct.map ωD (AlgHom.id r.D r.E)).toRingHom

/-- The change of base keeps the restriction of the room. -/
theorem sheetMap_res (x : r.E) : sheetMap r h h' ω hω (res r h x) = res r h' x := by
  let := (central r h).toAlgebra
  let := (central r h').toAlgebra
  change Algebra.TensorProduct.map _ _ ((1 : E) ⊗ₜ[r.D] x) = (1 : E') ⊗ₜ[r.D] x
  simp

/-- The change of base is `ω` on the base. -/
theorem sheetMap_algebraMap (y : E) :
    sheetMap r h h' ω hω (algebraMap E (Sheet r h) y) = algebraMap E' (Sheet r h') (ω y) := by
  let := (central r h).toAlgebra
  let := (central r h').toAlgebra
  change Algebra.TensorProduct.map _ _ (y ⊗ₜ[r.D] (1 : r.E)) = ω y ⊗ₜ[r.D] (1 : r.E)
  simp

end SheetAlgebras

/-! ### Changing the base of a tensor product -/

namespace PiBase

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W N : Type} [CommRing W] [CommRing N]
  (ω : W →+* N) {X Y : ι → Type} [∀ i, CommRing (X i)] [∀ i, CommRing (Y i)]
  [∀ i, Algebra W (X i)] [∀ i, Algebra N (Y i)]
  (g : ∀ i, X i →+* Y i) (hg : ∀ i w, g i (algebraMap W (X i) w) = algebraMap N (Y i) (ω w))

/-- **The tensor product of maps over a change of base** `ω : W → N`: the product of the
factors `g i` followed by the inclusions of the factors. -/
def map : (⨂[W] i, X i) →+* ⨂[N] i, Y i :=
  letI : Algebra W (⨂[N] i, Y i) := ((algebraMap N (⨂[N] i, Y i)).comp ω).toAlgebra
  (PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra W ι (⨂[N] i, Y i)).compLinearMap fun i =>
      { toFun := fun x => PiTensorProduct.singleAlgHom (R := N) (A := Y) i (g i x)
        map_add' := fun x y => by simp only [map_add]
        map_smul' := fun w x => by
          simp only [RingHom.id_apply, Algebra.smul_def, map_mul, hg, AlgHom.commutes]
          rfl })
    (by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, map_one, Finset.prod_const_one])
    (fun x y => by
      simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply, map_mul, Finset.prod_mul_distrib])).toRingHom

/-- On a factor, the map is the factor map. -/
theorem map_single (i : ι) (x : X i) :
    map ω g hg (PiTensorProduct.singleAlgHom (R := W) (A := X) i x) =
      PiTensorProduct.singleAlgHom (R := N) (A := Y) i (g i x) := by
  simp only [map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PiTensorProduct.singleAlgHom_apply,
    PiTensorProduct.liftAlgHom_apply, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj, ← PiTensorProduct.one_def]
  · simp

omit [DecidableEq ι] in
/-- A tensor product of finite algebras is finite. -/
theorem finite_pi [∀ i, Module.Finite W (X i)] : Module.Finite W (⨂[W] i, X i) :=
  PiTensorProduct.finite

end PiBase

/-! ### The frames over the spread -/

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)

variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

namespace AtSpread

open scoped Classical in
/-- **The vertex conditions on the spread**: the product of the differences of each vertex and
the other holes of its line, on the spread. -/
def vertexCond : B.ring :=
  ∏ v : Σ t, J t, ∏ i ∈ (a.line v.1).M.line.holes.erase ((a.line v.1).M.centre v.2),
    (a.line v.1).M.D.toSpread ((a.line v.1).M.centre v.2 - i)

/-- **The base of the continuation**: the spread with the vertex conditions inverted. -/
abbrev W : Type := Localization.Away (vertexCond a)

/-- The seed base of a line, on the base of the continuation. -/
def lineBase (t : S) : (a.line t).M.D.R →+* W a :=
  (algebraMap B.ring (W a)).comp (a.line t).M.D.toSpread

omit [IsAlgClosed k] [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- Over the base of the continuation each vertex stays apart from the other holes. -/
theorem clearW (v : Σ t, J t) : SheetAlgebras.ClearOver (a.line v.1).M.line
    ((a.line v.1).M.centre v.2) (lineBase a v.1) := by
  classical
  intro i hi ne
  have hd : (a.line v.1).M.D.toSpread ((a.line v.1).M.centre v.2 - i) ∣ vertexCond a := by
    unfold vertexCond
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨ne, hi⟩)
  have hu := isUnit_of_dvd_unit (map_dvd (algebraMap B.ring (W a)) hd)
    (IsLocalization.Away.algebraMap_isUnit (vertexCond a))
  rw [← map_sub]
  exact hu

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
include F levels in
/-- The vertex conditions are units on the translated cover. -/
theorem isUnit_vertexCond : IsUnit (C.P.fromSpread B.ring (vertexCond a)) := by
  classical
  unfold vertexCond
  simp only [map_prod]
  refine IsUnit.prod_iff.mpr fun v _ => IsUnit.prod_iff.mpr fun i hi => ?_
  obtain ⟨ne, hi⟩ := Finset.mem_erase.mp hi
  have hu := a.clear F levels v i hi ne
  rw [← map_sub] at hu
  exact hu

/-- The base of the continuation maps into the translated cover. -/
def toCover : W a →+* C.P.Cover B.ring :=
  IsLocalization.Away.lift (vertexCond a) (isUnit_vertexCond a F levels)

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
theorem toCover_lineBase (t : S) : (toCover a F levels).comp (lineBase a t) = a.coverBase t := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, lineBase, toCover, IsLocalization.Away.lift_eq]
  rfl

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
include F levels in
/-- **The base of the continuation is a domain** when the translated cover is nonzero. -/
theorem isDomain [Nontrivial (C.P.Cover B.ring)] : IsDomain (W a) := by
  have := B.M.domain
  have h0 : vertexCond a ≠ 0 := by
    intro h
    have hu := isUnit_vertexCond a F levels
    rw [h, map_zero] at hu
    exact not_isUnit_zero hu
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (W a)
    (M := Submonoid.powers (vertexCond a)) (powers_le_nonZeroDivisors_of_noZeroDivisors h0)

/-- The central fibre over the base of the continuation of the room of a vertex. -/
abbrev sheet (v : Σ t, J t) : Type :=
  SheetAlgebras.Sheet (AtOrder.room a F levels e₀ he₀ v) (clearW a v)

/-- **The frames over the spread**: the product of the sheets over the base of the
continuation. -/
abbrev T : Type := ⨂[W a] v, sheet a F levels e₀ he₀ v

/-- The change of base of the sheet of a vertex to the translated cover. -/
def sheetToCover (v : Σ t, J t) :
    sheet a F levels e₀ he₀ v →+* AtOrder.sheet a F levels e₀ he₀ v :=
  SheetAlgebras.sheetMap _ (clearW a v) (a.clear F levels v) (toCover a F levels)
    (toCover_lineBase a F levels v.1)

omit [DecidableEq S] [∀ i, DecidableEq (J i)] in
/-- The change of base of a sheet is the map of bases on the base. -/
theorem sheetToCover_algebraMap (v : Σ t, J t) (w : W a) :
    sheetToCover a F levels e₀ he₀ v (algebraMap (W a) (sheet a F levels e₀ he₀ v) w) =
      algebraMap (C.P.Cover B.ring) (AtOrder.sheet a F levels e₀ he₀ v) (toCover a F levels w) :=
  SheetAlgebras.sheetMap_algebraMap _ _ _ _ _ w

/-- **The map of the frames over the spread into the joint algebra.** -/
def toJoint : T a F levels e₀ he₀ →+* AtOrder.joint a F levels e₀ he₀ :=
  PiBase.map (toCover a F levels) (sheetToCover a F levels e₀ he₀)
    (sheetToCover_algebraMap a F levels e₀ he₀)

/-- **The frames over the spread of the actual joint cover.** -/
def jointSpread [Nontrivial (C.P.Cover B.ring)] : a.JointSpread F levels e₀ he₀ where
  W := W a
  connW := @IrreducibleSpace.connectedSpace (PrimeSpectrum (W a)) _
    (@PrimeSpectrum.irreducibleSpace (W a) _ (isDomain a F levels))
  T := T a F levels e₀ he₀
  etaleT := by
    have : ∀ v, Algebra.Etale (W a) (sheet a F levels e₀ he₀ v) := fun _ => inferInstance
    have : ∀ v, Module.Finite (W a) (sheet a F levels e₀ he₀ v) := fun _ => inferInstance
    exact MarkingAlgebra.etale
  finiteT := by
    have : ∀ v, Module.Finite (W a) (sheet a F levels e₀ he₀ v) := fun _ => inferInstance
    exact PiBase.finite_pi (X := sheet a F levels e₀ he₀)
  φ := toJoint a F levels e₀ he₀
  centre v := SheetAlgebras.central _ (clearW a v)
  frame v := (PiTensorProduct.singleAlgHom (R := W a) (A := sheet a F levels e₀ he₀) v
    ).toRingHom.comp (SheetAlgebras.res _ (clearW a v))
  frame_base v d := by
    change PiTensorProduct.singleAlgHom (R := W a) (A := sheet a F levels e₀ he₀) v
      (SheetAlgebras.res _ (clearW a v) (algebraMap _ _ d)) = _
    rw [SheetAlgebras.res_algebraMap]
    exact AlgHom.commutes _ _
  frame_joint v := by
    refine RingHom.ext fun x => ?_
    show toJoint a F levels e₀ he₀ (PiTensorProduct.singleAlgHom (R := W a)
      (A := sheet a F levels e₀ he₀) v (SheetAlgebras.res _ (clearW a v) x)) = _
    rw [toJoint, PiBase.map_single, sheetToCover, SheetAlgebras.sheetMap_res]
    rfl

end AtSpread

end SeedLines

end SectionConjecture.LogBound.TraceCharts
