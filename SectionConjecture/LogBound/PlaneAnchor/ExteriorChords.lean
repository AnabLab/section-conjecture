import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.DiscClock

/-!
# Replacing an arc of the complete exterior in the affine chart

Only the chosen central arc has to avoid the line at infinity. Compactness
keeps its motion in the affine chart on a single neighbourhood. The product
prescribes the ends at the marked seams, and the original path used for
the Betti comparison lives in the complete fibre.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Filter Topology Set
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {H : Cuts F A U K r u v} (P : H.Product π j V O)

/-- The affine point in the total space represents this point of the moving exterior. -/
def AtPoint (s : ↥V) (o : O) (x : ℂ × ℂ) : Prop :=
  ∃ z : F.fibre s.val, z.val = x ∧ j (Pencil.insert (H.sub (P.sub s.property)) z) = P.map (s,o)

theorem at_label (s : ↥V) (e : E × Bool) (a : Circle) :
    P.AtPoint s (P.label e a) (H.point e.1 e.2 (P.sub s.property) a).val.2 := by
  let z := H.point e.1 e.2 (P.sub s.property) a
  have h : z.val.1 = s.val := by
    unfold z point
    split <;> rfl
  have he : F.equation (s.val, z.val.2) = 0 := by
    rw [← h]
    exact z.property.2
  refine ⟨⟨z.val.2, he⟩, rfl, ?_⟩
  rw [P.rim, H.rim_eq j e (P.sub s.property) a]
  exact congrArg j (Subtype.ext (Prod.ext h.symm rfl))

variable {P} {s : ↥V} {o : O} {x x' : ℂ × ℂ}

theorem AtPoint.unique (hx : P.AtPoint s o x) (hx' : P.AtPoint s o x')
    (hj : Function.Injective j) : x = x' := by
  obtain ⟨z, rfl, hz⟩ := hx
  obtain ⟨z', rfl, hz'⟩ := hx'
  exact congrArg (fun z : F.locus U => z.val.2) (hj (hz.trans hz'.symm))

theorem AtPoint.slice (hx : P.AtPoint s o x) {Y : Type} [TopologicalSpace Y]
    {i : C(Y, X)} (D : P.Slice s i) {z : F.fibre s.val} (hz : z.val = x) :
    D.affine z = D.old o := by
  obtain ⟨z', e, h⟩ := hx
  obtain rfl : z = z' := Subtype.ext (hz.trans e.symm)
  exact D.embed ((D.inc _).trans (h.trans (D.eq _).symm))

variable (P) (hj : IsOpenEmbedding j) (base : ∀ z, π (j z) = z.val.1)
    (δ : C(I, O)) {s₀ : ↥V} {γ : I → ℂ × ℂ}
    (central : ∀ t, P.AtPoint s₀ (δ t) (γ t))

include hj base central in
/-- Restrict the continuous motion of the whole arc to the affine chart. -/
theorem affine_motion :
    ∃ W ∈ 𝓝 s₀, ∃ g : C(↥W × I, ℂ × ℂ), ∀ (s : ↥W) t, P.AtPoint s.val (δ t) (g (s,t)) := by
  let M := fun z : ↥V × I => P.map (z.1, δ z.2)
  have hm : Continuous M := P.map.continuous.comp
    (continuous_fst.prodMk (δ.continuous.comp continuous_snd))
  let W := {s : ↥V | ∀ t, M (s,t) ∈ range j}
  have hw : W ∈ 𝓝 s₀ := by
    have h : ∀ᶠ s : ↥V in 𝓝 s₀, ∀ t ∈ (univ : Set I), M (s,t) ∈ range j := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro t _
      obtain ⟨z, _, hz⟩ := central t
      exact (hm.tendsto (s₀,t)).eventually (hj.isOpen_range.eventually_mem ⟨_, hz⟩)
    change ∀ᶠ s : ↥V in 𝓝 s₀, ∀ t, M (s,t) ∈ range j
    exact h.mono fun _ h' t => h' t (mem_univ _)
  have lift (z : ↥W × I) : ∃ a, j a = M (z.1.val,z.2) := z.1.property z.2
  choose a ha using lift
  have ca : Continuous a := by
    apply hj.isEmbedding.continuous_iff.mpr
    exact (hm.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).congr
      fun z => (ha z).symm
  refine ⟨W, hw, ⟨fun z => (a z).val.2, (continuous_subtype_val.comp ca).snd⟩, ?_⟩
  intro s t
  have e : (a (s,t)).val.1 = s.val.val :=
    (base _).symm.trans ((congrArg π (ha (s,t))).trans (P.base _ _))
  have he : F.equation (s.val.val, (a (s,t)).val.2) = 0 := by
    rw [← e]
    exact (a (s,t)).property.2
  refine ⟨⟨(a (s,t)).val.2, he⟩, rfl, ?_⟩
  refine Eq.trans ?_ (ha (s,t))
  exact congrArg j (Subtype.ext (Prod.ext e.symm rfl))

include hj base central in
/-- A fixed subdivision with all endpoint identities and the original
complete-fibre path. No regularity of the exterior product is needed. -/
theorem chords {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : S × G × ℂ → ℂ}
    {q : S × G × ℂ} (D : Arc.Chain F.equation B w s₀.val q γ)
    {b : Fin (D.n+1) → S × G × ℂ → ℂ × ℂ} (hb : D.Vertices s₀.val b)
    (ends : ∀ᶠ s : ↥V in 𝓝 s₀, P.AtPoint s (δ 0) (b 0 s.val) ∧
      P.AtPoint s (δ 1) (b (Fin.last D.n) s.val)) :
    ∀ᶠ s : ↥V in 𝓝 s₀, D.Inside s.val (fun i => b i s.val) ∧
      ∃ (e : I → ℂ × ℂ) (R : D.Replacement s.val e (fun i => b i s.val)),
        e 0 = b 0 s.val ∧ e 1 = b (Fin.last D.n) s.val ∧
        ∀ (Y : Type) [TopologicalSpace Y] (i : C(Y, X)) (L : P.Slice s i) (t : I),
          L.affine (R.old t) = L.old (δ t) := by
  obtain ⟨W, hW, g, hg⟩ := P.affine_motion hj base δ central
  let x : ↥W := ⟨s₀, mem_of_mem_nhds hW⟩
  have h₀ (t : I) : g (x,t) = γ t := (hg x t).unique (central t) hj.injective
  let u := fun s : ↥W => s.val.val
  have hu : Tendsto u (𝓝 x) (𝓝 s₀.val) :=
    (continuous_subtype_val.comp continuous_subtype_val).tendsto x
  have he : ∀ᶠ s in 𝓝 x, g (s,0) = b 0 (u s) ∧ g (s,1) = b (Fin.last D.n) (u s) := by
    filter_upwards [(continuous_subtype_val.tendsto x).eventually ends] with s h
    exact ⟨(hg s 0).unique h.1 hj.injective, (hg s 1).unique h.2 hj.injective⟩
  have hf : ∀ᶠ s in 𝓝 x, ∀ t, F.equation (u s, g (s,t)) = 0 := by
    refine Eventually.of_forall fun s t => ?_
    obtain ⟨z, hz, _⟩ := hg s t
    rw [← hz]
    exact z.property
  rw [← nhdsWithin_eq_nhds.mpr hW]
  refine (eventually_nhds_subtype_iff W x _).mp ?_
  filter_upwards [D.fixed_replacement hb hu g.continuous h₀ hf he] with s h
  obtain ⟨inside, ⟨R⟩, ha, hb'⟩ := h
  exact ⟨inside, _, R, ha, hb', fun _ _ _ L t => (hg s t).slice L (R.original t)⟩

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product
