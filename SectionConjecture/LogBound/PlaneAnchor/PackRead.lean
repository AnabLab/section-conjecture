import SectionConjecture.LogBound.PlaneAnchor.PieceMotion

/-!
# Packing readings on varying fibres

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The affine readings
are checked only after the paths have been assembled. Keeping the
prescribed vertices allows an exterior continuation and a crossing
to meet at exactly the same point on each sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open AlgebraicGeometry Filter Topology Set MvPolynomial
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {ι S G J : Type} [Fintype J] [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Pencil S G} {p : S}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {w : J → ℂ}
    {P Q : MvPolynomial (Fin 2) ℂ} {a : ι → ℂ × ℂ} {n : ℕ}

namespace ReadsBlock

/-- Mapping a path commutes with concatenation in the given order. -/
theorem mapped_concat {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (v : Fin (n + 1) → X) (q : ∀ j : Fin n, Path (v j.castSucc) (v j.succ))
    (f : X → Y) (hf : Continuous f) :
    (Path.concat v q).map hf =
      Path.concat (f ∘ v) (fun i => (q i).map hf) := by
  induction n with
  | zero => rw [Path.concat_zero, Path.concat_zero]; rfl
  | succ n ih =>
    erw [Path.concat_succ, Path.map_trans, Path.concat_succ]
    exact congrArg (fun l => l.trans ((q (Fin.last n)).map hf))
      (ih (v ∘ Fin.castSucc) (fun i => q i.castSucc))

omit [Fintype J] in
/-- The clock readings of the individual paths give the packed reading
with the prescribed endpoint vertices, also after projection. -/
theorem concat {t τ : ℂ} (E : Fin n → PeriodBlock J (0 : ℂ) id (0 : ℂ))
    (v : Fin (n + 1) → F.fibre (p,0,t))
    (q : ∀ i : Fin n, Path (v i.castSucc) (v i.succ))
    (h : ∀ i, ReadsBlock F p B (E i) t τ (q i)) :
    ReadsBlock F p B (PeriodBlock.pack E) t τ (Path.concat v q) := by
  intro Y X Y' P Q A k aff Z _ f
  let L := fun i => Classical.choice (h i Y X Y' P Q A k aff Z f)
  refine PeriodBlock.Leg.of_blocks (Y := Y) (y := t) (τ := τ) (f := f)
    (l := ((Path.concat v q).map k.continuous).map f.continuous)
    E (fun i => (L i).block) (k ∘ v) (fun i => (L i).matches_block)
    (fun i => (L i).start) (fun i => (L i).stop) ?_
  intro c hc
  rw [mapped_concat v q k k.continuous, mapped_concat _ _ f f.continuous,
    Arc.pathEval_concat _ _ hc]
  exact Finset.sum_congr rfl (fun i _ => (L i).read c hc)

omit [Fintype J] in
/-- Specify a measured path by its values in the plane. Transport its
conclusion to any lift with those same values, forgetting endpoint casts. -/
theorem congr {t τ : ℂ} {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)} {x y x' y' : F.fibre (p,0,t)}
    {q : Path x y} {q' : Path x' y'} (h : ReadsBlock F p B D t τ q)
    (e : ∀ s, (q s).val = (q' s).val) : ReadsBlock F p B D t τ q' := by
  have a : x = x' := Subtype.ext (by simpa using e 0)
  have b : y = y' := Subtype.ext (by simpa using e 1)
  subst x' y'
  have eq : q = q' := Path.ext (funext fun s => Subtype.ext (e s))
  exact eq ▸ h

end ReadsBlock

namespace TraceCharts.Track

/-- Concatenation of the raw curves, independent of proof terms witnessing
fibre membership and agreement of the two ends at a vertex. -/
def assemble : {k : ℕ} → (ℂ × ℂ) → (Fin k → I → ℂ × ℂ) → I → ℂ × ℂ
  | 0, x, _ => fun _ => x
  | k + 1, x, q => CrossingChain.paste (assemble (k := k) x (fun i => q i.castSucc))
      (q (Fin.last k))

/-- Evaluation in the plane commutes with this concatenation. -/
theorem assemble_eq {X : Type} [TopologicalSpace X] (f : X → ℂ × ℂ)
    (v : Fin (n + 1) → X) (q : ∀ i : Fin n, Path (v i.castSucc) (v i.succ))
    (g : Fin n → I → ℂ × ℂ) (eq : ∀ i t, f (q i t) = g i t) (s : I) :
    f (Path.concat v q s) = assemble (f (v 0)) g s := by
  induction n generalizing s with
  | zero => rw [Path.concat_zero]; rfl
  | succ k ih =>
    erw [Path.concat_succ, Path.trans_apply, assemble]
    unfold CrossingChain.paste
    split_ifs
    · exact ih (v ∘ Fin.castSucc) (fun i => q i.castSucc)
        (fun i => g i.castSucc) (fun i => eq i.castSucc) _
    · exact eq _ _

variable {T : TraceCharts F p a B w P Q} {γ : I → ℂ × ℂ}
    {l r : Arc.Endpoint F p 0} {D : PeriodBlock J (0 : ℂ) id (0 : ℂ)} {time logTime : I → ℂ}
    {raw : ℂ → ℂ → I → ℂ × ℂ}

/-- Lift a planar path using prescribed vertices in the actual fibre. -/
def lift (L : T.Track γ l r D time logTime raw) (i : I)
    {x y : F.fibre (p,0,time i)} (hx : x.val = l.moving (p,0,time i))
    (hy : y.val = r.moving (p,0,time i)) : Path x y where
  toFun s := ⟨L.path i s, L.fibre i s⟩
  continuous_toFun := (L.path i).continuous.subtype_mk (L.fibre i)
  source' := Subtype.ext ((L.path i).source.trans hx.symm)
  target' := Subtype.ext ((L.path i).target.trans hy.symm)

/-- The same representative works after replacing the endpoint proofs. -/
theorem lift_reads (L : T.Track γ l r D time logTime raw) (i : I) (hi : time i ≠ 0)
    {x y : F.fibre (p,0,time i)} (hx : x.val = l.moving (p,0,time i))
    (hy : y.val = r.moving (p,0,time i)) :
    ReadsBlock F p B D (time i) (logTime i) (L.lift i hx hy) ∧
    ∃ q₀ : Path x y, (L.lift i hx hy).Homotopic q₀ ∧
      ∀ s, (q₀ s).val = raw (time i) (logTime i) s := by
  obtain ⟨u, v, q, read, eq, q₀, hom, val⟩ := L.reads i hi
  have e : ∀ s, (q s).val = (L.lift i hx hy s).val := eq
  have eu : u = x := Subtype.ext (by simpa using e 0)
  have ev : v = y := Subtype.ext (by simpa using e 1)
  subst u v
  have hq : q = L.lift i hx hy := Path.ext (funext fun s => Subtype.ext (eq s))
  exact ⟨read.congr eq, q₀, hq ▸ hom, val⟩

end TraceCharts.Track

end SectionConjecture.LogBound.PlaneAnchor.Node
