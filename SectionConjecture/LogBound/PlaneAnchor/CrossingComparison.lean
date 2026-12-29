import SectionConjecture.LogBound.PlaneAnchor.AxisPatch
import SectionConjecture.LogBound.PlaneAnchor.MeasureTrace
import SectionConjecture.LogBound.PlaneAnchor.CrossingFamily

/-!
# Betti comparison for a passage through a node

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. A closed cochain
has a primitive on each contractible central patch. If a vertex is the
node, the two incident legs use the same auxiliary cut. Its displacement
therefore changes the two readings by opposite amounts. At a regular
vertex the correction vanishes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Set MvPolynomial
open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S} {o : ℂ × ℂ}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ}
    {X A : Type} [TopologicalSpace X] [AddCommGroup A]
    {j : C(F.fibre (p, 0, 0), X)} {c : (cochain A X).E 1}

namespace CrossingSite

variable (M : CrossingSite F p o B w P Q)

/-- Both closed discs in the central fibre, all the way to the common
radius. The open neighbourhood used for subdivision can be smaller. -/
def region : Set (ℂ × ℂ) :=
  M.chart.patch F (p, 0, 0) M.localData.r M.localData.r

private theorem norm_radius : ‖(M.localData.r : ℂ)‖ = M.localData.r := by
  simp [abs_of_pos M.localData.pos]

/-- The patch is contractible before mapping it to the target of the
cochain. This does not require an embedding of the entire affine fibre. -/
theorem region_contractible : ContractibleSpace M.region := by
  let f : C(F.fibre (p, 0, 0), ℂ × ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  have eq : f '' (Subtype.val ⁻¹' M.region) = M.region := by
    ext z
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact hb
    · intro hz
      exact ⟨⟨z, hz.1⟩, hz, rfl⟩
  rw [← eq]
  exact M.localData.box.self_of_nhds.toWindow.central_contractible M.norm_radius.le
    M.norm_radius.le rfl f (fun _ _ _ _ h => Subtype.ext h)

private theorem region_of_norm {z : ℂ × ℂ} (he : z ∈ F.fibre (p, 0, 0))
    (hi : M.chart.xy ((p, 0, 0), M.chart.faceUV p 0 z) = z)
    (hb : ‖M.chart.faceUV p 0 z‖ ≤ M.localData.r) :
    z ∈ M.region := by
  refine ⟨he, hi, ?_, ?_⟩
  · exact (norm_fst_le _).trans (hb.trans M.norm_radius.ge)
  · exact (norm_snd_le _).trans (hb.trans M.norm_radius.ge)

/-- Regular points and the node itself lie in the same closed patch. -/
theorem region_old {z : ℂ × ℂ} (hz : z ∈ M.localData.O) (he : F.central (p, z) = 0) :
    z ∈ M.region := by
  refine M.region_of_norm ((F.equation_face p 0 z).trans he)
    (M.localData.inverse z hz) ?_
  by_cases hn : z = o
  · subst z
    have e : M.chart.faceUV p 0 o = 0 := M.valid.origins.self_of_nhds
    rw [e, norm_zero]
    exact M.localData.pos.le
  · exact (M.localData.axes _ hz he hn).2.2.le

/-- Every point of the replacement track at zero lies in the same patch,
including the intermediate cut of a two-crossing leg. -/
theorem region_motion {time logTime : I → ℂ} {x z : ℂ × ℂ}
    {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)} {raw : ℂ → ℂ → I → ℂ × ℂ}
    (L : CrossingChain.Motion M.chart F p B M.localData.primitive.O
      M.localData.r time logTime x z D raw) {i : I} (hi : time i = 0) (s : I) :
    L.path i s ∈ M.region := by
  let z := L.path i s
  have h : z ∈ F.fibre (p, 0, time i) ∧
      M.chart.xy ((p, 0, time i), M.chart.uv ((p, 0, time i), z)) = z ∧
      ‖M.chart.uv ((p, 0, time i), z)‖ ≤ M.localData.r :=
    ⟨(L.patch i s).1, (L.patch i s).2.2⟩
  rw [hi] at h
  exact M.region_of_norm h.1 h.2.1 h.2.2

/-- Central position of the chosen endpoint after continuing the cut. -/
def displaced (z : ℂ × ℂ) : ℂ × ℂ :=
  M.chart.moveCut (M.localData.cut M.aux z) (p, 0, 0)

theorem displaced_regular {z : ℂ × ℂ} (hz : z ∈ M.localData.O) (hn : z ≠ o) :
    M.displaced z = z := by
  rw [displaced, Chart.moveCut_zero]
  simpa only [Chart.Crossings.cut, hn, and_false, ↓reduceIte] using M.localData.inverse z hz

end CrossingSite

namespace TraceCharts

/-- A local primitive on every labelled patch for a fixed closed cochain.
Only values on the closed patch matter. -/
structure Primitives (T : TraceCharts F p a B w P Q) (j : C(F.fibre (p, 0, 0), X))
    (c : (cochain A X).E 1) where
  value : ι → ℂ × ℂ → A
  read : ∀ i {x y : X} (q : Path x y) (z : I → ℂ × ℂ), Continuous z →
    ∀ h : ∀ t, z t ∈ (T.site i).region, (∀ t, j ⟨z t, (h t).1⟩ = q t) →
      pathEval q c = value i (z 1) - value i (z 0)

variable (T : TraceCharts F p a B w P Q)

/-- Pull the cochain back along the map from the affine central fibre. -/
theorem primitives (j : C(F.fibre (p, 0, 0), X)) (hc : (cochain A X).Cycle c) :
    Nonempty (T.Primitives j c) := by
  classical
  let f (i : ι) : C((T.site i).region, X) :=
    j.comp ⟨fun b => ⟨b.val, b.property.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hp (i : ι) :
      ∃ v : (T.site i).region → A, ∀ ⦃x y : X⦄ (q : Path x y)
        (b : C(I, (T.site i).region)), (∀ t, f i (b t) = q t) →
          pathEval q c = v (b 1) - v (b 0) := by
    let := (T.site i).region_contractible
    exact ProbeTwist.exists_primitive hc (f i)
  choose v hv using hp
  let V (i : ι) (z : ℂ × ℂ) := if h : z ∈ (T.site i).region then v i ⟨z, h⟩ else 0
  refine ⟨⟨V, ?_⟩⟩
  intro i x y q z hz h he
  let b : C(I, (T.site i).region) := ⟨fun t => ⟨z t, h t⟩, hz.subtype_mk _⟩
  simp only [V, dite_eq_left (h 0), dite_eq_left (h 1)]
  exact hv i q b he

namespace Primitives

variable {T} (R : T.Primitives j c)

/-- The endpoint correction is a function of the original point. -/
def correction (z : ℂ × ℂ) : A := by
  classical
  exact if h : z ∈ range a then
    R.value h.choose ((T.site h.choose).displaced z) - R.value h.choose z else 0

theorem correction_regular {z : ℂ × ℂ} (h : z ∉ range a) : R.correction z = 0 := by
  unfold correction
  rw [dite_eq_right h]

theorem correction_node (i : ι) :
    R.correction (a i) = R.value i ((T.site i).displaced (a i)) - R.value i (a i) := by
  have h : a i ∈ range a := ⟨i, rfl⟩
  rw [correction, dite_eq_left h, T.inj h.choose_spec]

/-- A fixed endpoint section causes no displacement. -/
theorem correction_fixed {z : ℂ × ℂ} {hz : F.central (p, z) = 0}
    (h : (T.ends.vertex z hz).moving (p, 0, 0) = z) :
    R.correction z = 0 := by
  by_cases he : z ∈ range a
  · obtain ⟨i, rfl⟩ := he
    have e : (T.site i).displaced (a i) = a i :=
      (congrFun (T.ends.axis i (a i) hz (CrossingSite.core_centre T.site T.inj i)) _).symm.trans h
    rw [R.correction_node i, e, sub_self]
  · exact R.correction_regular he

/-- The original endpoints of an exterior chain are fixed by construction. -/
theorem exterior {γ : I → ℂ × ℂ}
    {h₀ : F.central (p, γ 0) = 0} {h₁ : F.central (p, γ 1) = 0}
    (L : Arc.ExteriorChain F p B γ (T.ends.vertex (γ 0) h₀) (T.ends.vertex (γ 1) h₁)) :
    R.correction (γ 0) = 0 ∧ R.correction (γ 1) = 0 :=
  ⟨R.correction_fixed L.start, R.correction_fixed L.finish⟩

/-- Each original endpoint in a core uses the correction for its unique
site. The replacement may travel outside that core in the closed patch. -/
theorem correction_at (i : ι) {z : ℂ × ℂ} (hz : z ∈ CrossingSite.core T.site i) :
    R.correction z = R.value i ((T.site i).displaced z) - R.value i z := by
  by_cases h : z ∈ range a
  · obtain ⟨k, rfl⟩ := h
    have e : k = i := CrossingSite.core_unique T.site
      (CrossingSite.core_centre T.site T.inj k) hz
    subst k
    exact R.correction_node i
  · rw [R.correction_regular h, (T.site i).displaced_regular hz.1 (fun e => h ⟨i, e.symm⟩),
      sub_self]

set_option maxHeartbeats 400000 in
/-- On a nodal interval the projected reading changes by the difference
of the endpoint corrections. The original path and the smoothed track
can have different endpoints, including when both ends are the node. -/
theorem compare (i : ι) {γ : I → ℂ × ℂ} (hγ : Continuous γ)
    (he : ∀ t, F.central (p, γ t) = 0)
    (hγi : ∀ t, γ t ∈ CrossingSite.core T.site i)
    {time logTime : I → ℂ} (zero : time 0 = 0)
    {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)} {raw : ℂ → ℂ → I → ℂ × ℂ}
    (L : CrossingChain.Motion (T.site i).chart F p B (T.site i).localData.primitive.O
      (T.site i).localData.r time logTime
      ((T.site i).localData.cut (T.site i).aux (γ 0))
      ((T.site i).localData.cut (T.site i).aux (γ 1)) D raw)
    {x y x' y' : X} (q : Path x y) (q' : Path x' y')
    (old : ∀ t, ∀ h : γ t ∈ F.fibre (p, 0, 0), j ⟨γ t, h⟩ = q t)
    (new : ∀ t, ∀ h : L.path 0 t ∈ F.fibre (p, 0, 0), j ⟨L.path 0 t, h⟩ = q' t) :
    pathEval q' c = pathEval q c + (R.correction (γ 1) - R.correction (γ 0)) := by
  let M := T.site i
  have orig := R.read i q γ hγ (fun t => M.region_old (hγi t).1 (he t))
    (fun t => old t ((F.equation_face p 0 (γ t)).trans (he t)))
  have repl := R.read i q' (L.path 0) (L.path 0).continuous
    (M.region_motion L zero) (fun t => new t (M.region_motion L zero t).1)
  have start : L.path 0 0 = M.displaced (γ 0) :=
    (L.path 0).source.trans (congrArg
      (fun t => M.chart.moveCut (M.localData.cut M.aux (γ 0)) (p, 0, t)) zero)
  have stop : L.path 0 1 = M.displaced (γ 1) :=
    (L.path 0).target.trans (congrArg
      (fun t => M.chart.moveCut (M.localData.cut M.aux (γ 1)) (p, 0, t)) zero)
  rw [repl, orig, start, stop, R.correction_at i (hγi 1), R.correction_at i (hγi 0)]
  dsimp only [M]
  abel

/-- The affine version, with the new track followed by the original path
as in the comparison for an exterior chain. -/
theorem central_reading {c₀ : (cochain A (F.fibre (p, 0, 0))).E 1}
    (N : T.Primitives (ContinuousMap.id _) c₀)
    (i : ι) {γ : I → ℂ × ℂ} (hγi : ∀ t, γ t ∈ CrossingSite.core T.site i)
    {time logTime : I → ℂ} (zero : time 0 = 0)
    {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)} {raw : ℂ → ℂ → I → ℂ × ℂ}
    (L : CrossingChain.Motion (T.site i).chart F p B (T.site i).localData.primitive.O
      (T.site i).localData.r time logTime
      ((T.site i).localData.cut (T.site i).aux (γ 0))
      ((T.site i).localData.cut (T.site i).aux (γ 1)) D raw)
    {x z x' z' : F.fibre (p, 0, 0)} (q : Path x z) (l : Path x' z')
    (hq : ∀ s, (q s).val = L.path 0 s) (hl : ∀ s, (l s).val = γ s) :
    pathEval q c₀ = pathEval l c₀ + (N.correction (γ 1) - N.correction (γ 0)) := by
  have hc : Continuous γ := by
    rw [← funext hl]
    exact continuous_subtype_val.comp l.continuous
  have he (s : I) : F.central (p, γ s) = 0 := by
    rw [← hl]
    exact (F.equation_face p 0 _).symm.trans (l s).property
  exact N.compare i hc he hγi zero L l q
    (fun s _ => Subtype.ext (hl s).symm) (fun s _ => Subtype.ext (hq s).symm)

/-- Interior corrections cancel even when the motion of a vertex is
nontrivial. The remaining ends may be joined by another subdivision. -/
theorem sum_corrections {n : ℕ} (z : Fin (n + 1) → ℂ × ℂ) (v u : Fin n → A)
    (read : ∀ i : Fin n, u i = v i +
      (R.correction (z i.succ) - R.correction (z i.castSucc))) :
    (∑ i, u i) = (∑ i, v i) + (R.correction (z (Fin.last n)) - R.correction (z 0)) := by
  let s := R.correction ∘ z
  simp_rw [read]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  refine congrArg ((∑ i, v i) + ·) ?_
  change (∑ i : Fin n, s i.succ) - (∑ i : Fin n, s i.castSucc) = s (Fin.last n) - s 0
  have e := (Fin.sum_univ_succ s).symm.trans (Fin.sum_univ_castSucc s)
  calc
    _ = (s 0 + ∑ i : Fin n, s i.succ) - (∑ i : Fin n, s i.castSucc) - s 0 := by abel
    _ = _ := by rw [e]; abel

end Primitives
end TraceCharts

end SectionConjecture.LogBound.PlaneAnchor.Node
