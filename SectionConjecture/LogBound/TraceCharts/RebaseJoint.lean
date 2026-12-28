import SectionConjecture.LogBound.TraceCharts.RebaseRooms

/-!
# A change of constants on the joint graph algebra

Apply the fibre comparison over the graph algebra itself. This
retains the entire restriction to every room and changes the
scalars on the translated cover, for whole families of points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock
open Filter Topology Trace TraceRows
open scoped TensorProduct

section
variable {B E A I : Type} [CommRing B] [CommRing E] [CommRing A] [Algebra B E]
  {D : I → Type} (r : ∀ i, D i → E) (p : A →+* B)
  (lift : ∀ {x y : B →+* E}, x.comp p = y.comp p → ∀ u : Sol x E,
    ∃ v : Sol y E, ∀ i a, v (r i a) = u (r i a))
  (ext : ∀ {x : B →+* E} (u v : Sol x E), (∀ i a, u (r i a) = v (r i a)) → u = v)

local notation "b₀" => algebraMap B E

include lift in
private theorem joint_map (j : B ≃+* B) (hb : j.toRingHom.comp p = p) :
    ∃ f : E →+* E, (∀ b, f (b₀ b) = b₀ (j b)) ∧ ∀ i a, f (r i a) = r i a := by
  let x := algebraMap B E
  let y := x.comp j.toRingHom
  have h : x.comp p = y.comp p :=
    RingHom.ext fun a => congrArg x (RingHom.congr_fun hb a).symm
  let u : Sol x E := ⟨RingHom.id _, fun _ => rfl⟩
  obtain ⟨v, hv⟩ := lift h u
  exact ⟨v.toRingHom, v.commutes, hv⟩

include ext in
private theorem joint_left {j : B ≃+* B} {f f' : E →+* E}
    (hf : ∀ b, f (b₀ b) = b₀ (j b)) (hf' : ∀ b, f' (b₀ b) = b₀ (j.symm b))
    (hr : ∀ i a, f (r i a) = r i a) (hr' : ∀ i a, f' (r i a) = r i a) :
    Function.LeftInverse f' f := by
  let u : Sol (algebraMap B E) E := ⟨f'.comp f, fun b => by
    change f' (f (algebraMap B E b)) = _
    rw [hf, hf', j.symm_apply_apply]⟩
  let v : Sol (algebraMap B E) E := ⟨RingHom.id _, fun _ => rfl⟩
  have he : u = v := ext u v fun i a => (congrArg f' (hr i a)).trans (hr' i a)
  exact fun a => DFunLike.congr_fun he a

include lift ext in
/-- Lift a change of the base fixing each named room function. -/
theorem joint_change (j : B ≃+* B) (hb : j.toRingHom.comp p = p) :
    ∃ f : E ≃+* E, (∀ b, f (b₀ b) = b₀ (j b)) ∧ ∀ i a, f (r i a) = r i a := by
  obtain ⟨f, hf, hr⟩ := joint_map r p lift j hb
  have hi : j.symm.toRingHom.comp p = p :=
    RingHom.ext fun a => j.symm_apply_eq.mpr (RingHom.congr_fun hb a).symm
  obtain ⟨f', hf', hr'⟩ := joint_map r p lift j.symm hi
  have hl := joint_left r ext (j := j) hf hf' hr hr'
  have ht := joint_left r ext (j := j.symm) hf' hf hr' hr
  exact ⟨RingEquiv.ofBijective f ⟨hl.injective, ht.surjective⟩, hf, hr⟩

end

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

variable [Fintype Λ₀] {Ω : Type} [CommRing Ω]

local notation "intoRoom" => R.roomToJoint paths frames levels vertices
local notation "inc" => algebraMap N₁ Joint

private theorem joint_ext {x : N₁ →+* Ω} (u v : Sol x Joint)
    (h : ∀ i a, u (intoRoom i a) = v (intoRoom i a)) : u = v := by
  let e := (MarkingAlgebra.solEquiv (A := fun i => sheetAt i) x).trans
    (Equiv.piCongrRight fun i => SheetAlgebras.solEquiv (rAt i)
      (R.clear_vertex (frames i) (levels i) (vertices i)) x)
  exact e.injective (funext fun i => Sol.ext (h i))

private theorem joint_lift {x y : N₁ →+* Ω} (h : x.comp R.coverBase = y.comp R.coverBase)
    (u : Sol x Joint) : ∃ v : Sol y Joint, ∀ i a, v (intoRoom i a) = u (intoRoom i a) := by
  let g := RingEquiv.refl Ω
  have h' : g.toRingHom.comp (x.comp R.coverBase) = y.comp R.coverBase := h
  exact ⟨R.changeRooms paths frames levels vertices g h' u,
    fun i a => (R.changeRooms_apply paths frames levels vertices g h' u i a).trans rfl⟩

/-- A single change on the full graph. Apply it before evaluating
at the parameter to get continuous families with the same rooms. -/
theorem joint_equiv (j : N₁ ≃+* N₁) (hb : j.toRingHom.comp R.coverBase = R.coverBase) :
    ∃ f : Joint ≃+* Joint, (∀ b, f (inc b) = inc (j b)) ∧
      ∀ i a, f (intoRoom i a) = intoRoom i a :=
  joint_change (E := Joint) (D := fun i => (rAt i).E) (fun i => (intoRoom i))
    R.coverBase (R.joint_lift paths frames levels vertices)
    (R.joint_ext paths frames levels vertices) j hb

end BlockModel
end SectionConjecture.LogBound.TraceCharts
