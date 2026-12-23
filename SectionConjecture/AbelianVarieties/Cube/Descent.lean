import SectionConjecture.AbelianVarieties.Cube.BaseChange
import OAI.NumberTheory.Transcendence.Geo.QC.SectionsBC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC
import OAI.NumberTheory.Transcendence.Geo.Proj.TwistQC
import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme

/-!
# Triviality of line bundles descends along field extensions

Let `X` be proper and geometrically integral over a field `k`, `K/k` a field extension and
`π : X_K → X` the projection. If `π^* M` is trivial then so is `M`
(`SectionConjecture.AV.Descent.isomorphic_one_of_pullback`).

Flat base change of global sections (`ModSh.Map.isBC_sections_flat`) writes every global section
of `π^* M` as a sum of `c • π^* s` with `s ∈ Γ(X, M)`. If `s t = 0` for all `s ∈ Γ(X, M)` and
`t ∈ Γ(X, M⁻¹)`, the same holds on `X_K`, contradicting a trivialisation of `π^* M`. So some
`s t ≠ 0`; it lies in `Γ(X, 𝒪)`, a field (`isField_of_universallyClosed`), so `s` vanishes
nowhere and `M` is trivial.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

noncomputable section

namespace SectionConjecture.AV.Descent

variable {X : Scheme.{0}}

/-- A global section of a line bundle, as a raw section. -/
def raw (L : X.Line) (s : L.toMod.Sections) : X.Raw := fun x => s x ()

theorem reg_raw (L : X.Line) (s : L.toMod.Sections) : L.Reg (raw L s) :=
  LineBundle.toMod_global.mp s.isGlobal

/-- A regular raw section, as a global section. -/
def sec (L : X.Line) (s : X.Raw) (hs : L.Reg s) : L.toMod.Sections :=
  L.toMod.sheets.mkGlobal s (LineBundle.toMod_global.mpr hs)

@[simp] theorem raw_sec (L : X.Line) (s : X.Raw) (hs : L.Reg s) : raw L (sec L s hs) = s := rfl

/-- On an integral scheme universally closed over a field, a nonzero regular function is a
unit at every point. -/
theorem isUnit_of_reg {k : Type} [Field k] (f : X ⟶ Spec (.of k)) [IsIntegral X]
    [UniversallyClosed f] {r : X.Raw} (hr : (1 : X.Line).Reg r) (h0 : r ≠ 0) (x : X) :
    IsUnit (r x) := by
  have hr' : X.RegOn (⊤ : X.Opens) r := fun y _ => (hr y).scheme
  let γ := hr'.sectionOf
  have hγ : γ ≠ 0 := by
    intro e
    apply h0
    funext y
    rw [← hr'.germOs_sectionOf y trivial]
    change X.germOs ⊤ y trivial γ = 0
    rw [e, map_zero]
  let := (isField_of_universallyClosed k f).toField
  have hu : IsUnit γ := hγ.isUnit
  rw [← hr'.germOs_sectionOf x trivial]
  exact hu.map _

variable {k K : Type} [Field k] [Field K] [Algebra k K]

/-- The base change map `Spec K → Spec k`. -/
noncomputable abbrev bcSpec (k K : Type) [Field k] [Field K] [Algebra k K] :
    Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

variable (f : X ⟶ Spec (.of k))

/-- If all products `s t` of global sections of `M` and `M⁻¹` vanish, so do all products
of global sections of their flat base changes. -/
theorem raw_mul_eq_zero [CompactSpace X] [QuasiSeparatedSpace X] {Y : Scheme.{0}} {p : Y ⟶ X}
    {g : Y ⟶ Spec (.of K)} (hpb : IsPullback p g f (Sp.map (algebraMap k K))) (M : X.Line)
    (h : ∀ s t : X.Raw, M.Reg s → (M⁻¹).Reg t → s * t = 0)
    (y : (p.map𝒪.lineMap M).toMod.Sections) (z : (p.map𝒪.lineMap M⁻¹).toMod.Sections) :
    raw _ y * raw _ z = 0 := by
  have hσ : (algebraMap k K).Flat := by
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  let : Module k M.toMod.Sections := Module.compHom _ f.spSections
  let : Module k (M⁻¹).toMod.Sections := Module.compHom _ f.spSections
  let : Module K (p.map𝒪.lineMap M).toMod.Sections := Module.compHom _ g.spSections
  let : Module K (p.map𝒪.lineMap M⁻¹).toMod.Sections := Module.compHom _ g.spSections
  have hbM : IsBC (algebraMap k K) (p.map𝒪.mapLine M).sections :=
    (p.map𝒪.mapLine M).isBC_sections_flat hpb hσ M.qc (p.map𝒪.isBC_mapLine M)
  have hbM' : IsBC (algebraMap k K) (p.map𝒪.mapLine M⁻¹).sections :=
    (p.map𝒪.mapLine M⁻¹).isBC_sections_flat hpb hσ M⁻¹.qc (p.map𝒪.isBC_mapLine M⁻¹)
  refine hbM.induction (motive := fun y => ∀ z, raw (p.map𝒪.lineMap M) y *
    raw (p.map𝒪.lineMap M⁻¹) z = 0) ?_ ?_ y z
  · intro c s z
    refine hbM'.induction (motive := fun z =>
      raw (p.map𝒪.lineMap M) (c • (p.map𝒪.mapLine M).sections s) *
        raw (p.map𝒪.lineMap M⁻¹) z = 0) ?_ ?_ z
    · intro d t
      funext q
      change g.spCoord c q * p.mapOs q (raw M s (p q)) *
        (g.spCoord d q * p.mapOs q (raw _ t (p q))) = (0 : Y.Os q)
      rw [mul_mul_mul_comm, ← map_mul]
      have e : raw M s (p q) * raw M⁻¹ t (p q) = 0 :=
        congrFun (h _ _ (reg_raw M s) (reg_raw _ t)) (p q)
      rw [e, map_zero, mul_zero]
    · intro z z' hz hz'
      change _ * (raw _ z + raw _ z') = 0
      rw [mul_add, hz, hz', add_zero]
  · intro y y' hy hy' z
    change (raw _ y + raw _ y') * _ = 0
    rw [add_mul, hy, hy', add_zero]

/-- Triviality of line bundles descends along a field extension `K/k`, for proper
geometrically integral `k`-schemes. -/
theorem isomorphic_one_of_pullback [IsProper f] [GeometricallyIntegral f] (M : X.Line)
    (h : ((pullback.fst f (bcSpec k K)).lineMap M).Isomorphic 1) : M.Isomorphic 1 := by
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  by_cases hst : ∃ s t : X.Raw, M.Reg s ∧ (M⁻¹).Reg t ∧ s * t ≠ 0
  · obtain ⟨s, t, hs, ht, h0⟩ := hst
    have hr : (1 : X.Line).Reg (s * t) := by
      have := hs.mul ht
      rwa [mul_inv_cancel] at this
    have hu (x : X) : IsUnit (s x) :=
      isUnit_of_mul_isUnit_left (isUnit_of_reg f hr h0 x)
    have hM : M.Reg (LineBundle.unitize s).val := fun x => (hs x).unitize (hu x)
    refine ⟨(LineBundle.unitize s)⁻¹, ?_⟩
    rw [LineBundle.Reg.eq_principalLine hM, ← map_mul, inv_mul_cancel, map_one]
  · push Not at hst
    exfalso
    obtain ⟨v, hv⟩ := h
    set p := pullback.fst f (bcSpec k K)
    have h1 : (p.lineMap M)⁻¹.Reg v.val := by
      have := LineBundle.principal_mul_eq_iff.mp hv
      rwa [one_div] at this
    have h2 : (p.lineMap M).Reg (v⁻¹).val := by
      simpa only [inv_inv] using h1.inv
    have h1' : (p.lineMap M⁻¹).Reg v.val := by
      rwa [map_inv]
    have := raw_mul_eq_zero f (IsPullback.of_hasPullback _ _) M hst (sec _ _ h2) (sec _ _ h1')
    have e : (v⁻¹).val * v.val = 0 := this
    rw [Units.inv_mul] at e
    obtain ⟨q₀⟩ : Nonempty (Spec (.of K)) := inferInstance
    obtain ⟨q, -⟩ := (Surjective.surj (f := pullback.snd f (bcSpec k K))) q₀
    exact one_ne_zero (α := (pullback f (bcSpec k K)).Os q) (congrFun e q)

end SectionConjecture.AV.Descent
