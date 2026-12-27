import SectionConjecture.Standard.HypersurfaceRigidity
import SectionConjecture.Standard.Semicontinuity
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Pull

/-!
# Extending a section from a fibre where `h¹ = 0`

Let `f : X → Spec B` be proper and flat, with `B` noetherian, and let `L` be a line bundle on `X`
with `h¹(X_p, L_p) = 0` for all `p ∈ Spec B`. Then the formation of `H⁰(X, L)` commutes with base
change (EGA III₂, 7.7.5 (II) and 7.7.10; openai/math's `ModSh.FiberDim.of_one`). So every section
of `L` on the fibre at `p` is, up to a factor in `κ(p)ˣ`, the restriction of a section of `L`
(`SectionSpreading.exists_reg_rawMap_eq`).
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace SectionConjecture.SectionSpreading

variable {B : Type} [CommRing B] {X : Scheme.{0}}

/-- Vanishing of `h^i` of a line bundle on a fibre over a field `κ` is preserved by an extension of
fields `κ → k`. -/
lemma h_pb_eq_zero {κ k : Type} [Field κ] [Field k] {ρ : B →+* κ} (τ : κ →+* k) (f : X ⟶ Sp B)
    [IsProper f] (L : X.Line) (i : ℤ) {F : Scheme.{0}} {j : F ⟶ X} {φ : F ⟶ Sp κ}
    (sq₀ : IsPullback j φ f (Sp.map ρ)) (h : (j.lineMap L).toMod.h φ i = 0) :
    (L.toMod.pb (pullback.fst f (Sp.map (τ.comp ρ)))).h (pullback.snd _ _) i = 0 := by
  have sq := IsPullback.of_hasPullback f (Sp.map (τ.comp ρ))
  have hτ : Sp.map τ ≫ Sp.map ρ = Sp.map (τ.comp ρ) := (Spec.map_comp _ _).symm
  let r : pullback f (Sp.map (τ.comp ρ)) ⟶ F :=
    sq₀.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Sp.map τ)
      (by rw [Category.assoc, hτ, pullback.condition])
  have hr : r ≫ j = pullback.fst f (Sp.map (τ.comp ρ)) := sq₀.lift_fst ..
  have sq' : IsPullback r (pullback.snd f (Sp.map (τ.comp ρ))) φ (Sp.map τ) := by
    refine IsPullback.of_right (h₁₂ := j) (v₁₃ := f) (h₂₂ := Sp.map ρ) ?_ (sq₀.lift_snd ..) sq₀
    rw [hr, hτ]
    exact sq
  have : IsProper φ := MorphismProperty.of_isPullback sq₀ ‹_›
  have : CompactSpace F := QuasiCompact.compactSpace_of_compactSpace φ
  have : QuasiSeparatedSpace F := quasiSeparatedSpace_of_quasiSeparated φ
  have hF : (j.lineMap L).toMod.VB := LineBundle.vb _
  have e := (r.map𝒪.isBC_mapLine (j.lineMap L)).h_eq sq' hF.fp.qc i
  have e' := (ModSh.pbLine (pullback.fst f (Sp.map (τ.comp ρ))) L).h_eq
    (pullback.snd f (Sp.map (τ.comp ρ))) i
  rw [e', ← hr,
    Scheme.Hom.comp_lineMap]
  exact e.trans h

/-- The fibre at `p ∈ Spec B` is the base change to the residue field `κ(p)`. -/
lemma isPullback_fiber (f : X ⟶ Sp B) (p : Sp B) :
    IsPullback (f.fiberι p) (f.fiberToSpecResidueField p) f
      (Sp.map ((Sp B).ptRes p).toRingHom) := by
  change IsPullback _ _ _ (Spec.map (Spec.preimage ((Sp B).fromSpecResidueField p)))
  rw [Spec.map_preimage]
  exact IsPullback.of_hasPullback _ _

/-- If `h^i` of a line bundle vanishes on the fibres at the points of `Spec B`, it vanishes on the
base change to every field. -/
lemma fiberDim_zero (f : X ⟶ Sp B) [IsProper f] (L : X.Line) (i : ℤ)
    (h : ∀ p : Sp B, ((f.fiberι p).lineMap L).toMod.h (k := (Sp B).residueField p)
      (f.fiberToSpecResidueField p) i = 0) :
    L.toMod.FiberDim f i 0 := by
  intro k _ σ
  obtain ⟨p, τ, rfl⟩ : ∃ (p : Sp B) (τ : (Sp B).residueField p →+* k),
      τ.comp ((Sp B).ptRes p).toRingHom = σ := by
    let a := Sp.pt σ
    refine ⟨a.support, a.evalRes' a.support rfl, ?_⟩
    rw [← Sp.toRingHom_map, Scheme.pt.ptRes_map_evalRes', Sp.toRingHom_pt]
  exact h_pb_eq_zero τ f L i (isPullback_fiber f p) (h p)

/-- Every element of the residue field at a point of `Spec B` is a quotient of elements of `B`. -/
lemma exists_mul_eq (p : Sp B) (c : (Sp B).residueField p) :
    ∃ a b, ((Sp B).ptRes p).toRingHom b ≠ 0 ∧
      c * ((Sp B).ptRes p).toRingHom b = ((Sp B).ptRes p).toRingHom a := by
  obtain ⟨r, s, hs, h⟩ := (Scheme.pt.mem_evalField_sp ((Sp B).ptRes p) c).mp
    (by rw [Scheme.pt.evalField_ptRes]; trivial)
  exact ⟨r, s, hs, by rw [h, div_mul_cancel₀ _ hs]⟩

/-- **Extending a section from a fibre.** Let `f : X → Spec B` be proper and flat, `B` noetherian,
and `L` a line bundle on `X` with `h¹(X_p, L_p) = 0` for all `p ∈ Spec B`. Let `Y` be the base
change of `X` along `σ : B → k`, where `k` is a field whose elements are quotients of elements of
the image of `B`. Then every section `s` of `L` on `Y` is the pullback of a section of `L` on `X`
times a unit of `k`.

EGA III₂, 7.7.5 (II) and 7.7.10; openai/math's `ModSh.FiberDim.of_one`. -/
theorem exists_reg_rawMap_eq [IsNoetherianRing B] (f : X ⟶ Sp B) [IsProper f] [Flat f]
    (L : X.Line) (h : ∀ p : Sp B, ((f.fiberι p).lineMap L).toMod.h (k := (Sp B).residueField p)
      (f.fiberToSpecResidueField p) 1 = 0)
    {k : Type} [Field k] {σ : B →+* k} (hσ : ∀ c : k, ∃ a b, σ b ≠ 0 ∧ c * σ b = σ a)
    {Y : Scheme.{0}} {q : Y ⟶ X} {g : Y ⟶ Sp k} (sq : IsPullback q g f (Sp.map σ))
    {s : Y.Raw} (hs : (q.lineMap L).Reg s) :
    ∃ (t : X.Raw) (v : Y.Raw), L.Reg t ∧ (∀ y, IsUnit (v y)) ∧ q.rawMap t = s * v := by
  have hv : L.toMod.VB := LineBundle.vb L
  let u : ModSh.Map q.map𝒪 L.toMod (q.lineMap L).toMod := q.map𝒪.mapLine L
  have hu : u.IsBC := q.map𝒪.isBC_mapLine L
  have hbc := ((fiberDim_zero f L 1 h).of_one hv.fp (hv.flatOver f)).2.sections sq hu
  let := Module.compHom L.toMod.Sections f.spSections
  let := Module.compHom (q.lineMap L).toMod.Sections g.spSections
  have key (y : (q.lineMap L).toMod.Sections) : ∃ (b : B) (x : L.toMod.Sections),
      σ b ≠ 0 ∧ u.sections x = σ b • y := by
    induction y using hbc.induction with
    | smul c x =>
      obtain ⟨a, b, hb, e⟩ := hσ c
      exact ⟨b, a • x, hb, by rw [hbc.map_smul, smul_smul, mul_comm, e]⟩
    | add y₁ y₂ h₁ h₂ =>
      obtain ⟨b₁, x₁, hb₁, e₁⟩ := h₁
      obtain ⟨b₂, x₂, hb₂, e₂⟩ := h₂
      refine ⟨b₁ * b₂, b₂ • x₁ + b₁ • x₂, by simp [hb₁, hb₂], ?_⟩
      rw [hbc.map_add, hbc.map_smul, hbc.map_smul, e₁, e₂, map_mul, smul_add, smul_smul,
        smul_smul, mul_comm (σ b₂)]
  obtain ⟨b, x, hb, e⟩ := key ((q.lineMap L).toMod.sheets.mkGlobal s (Sheets.global_of_regAt hs))
  refine ⟨fun y ↦ x y (), fun y ↦ g.spSections (σ b) y (), L.reg_sections x, fun y ↦ ?_, ?_⟩
  · change IsUnit (g.spSections (σ b) y ())
    rw [Scheme.Hom.spSections_apply]
    exact (IsUnit.mk0 _ hb).map (g.spStalk y)
  · funext y
    refine (congrArg (fun w : (q.lineMap L).toMod.Sections ↦ w y ()) e).trans ?_
    exact mul_comm (g.spSections (σ b) y ()) (s y)

end SectionConjecture.SectionSpreading
