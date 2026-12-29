import SectionConjecture.LogBound.LegendreBlock.Guard
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SectionGenerators

/-!
# Spanning at marks of the auxiliary section

A covering of the punctured lines need not be simply connected.
Lift loops through that covering and compare their endpoints using
the given marking. Keep both directions of the change of marking.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LegendreBlock

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- Use the actual marking on the cover of the family of lines. -/
structure Marking (P : MarkedLines T) (H : Hall) where
  base : C(↥P.dom, H.Pt)
  mark : C(P.Y, H.Mark)
  agrees (x) : H.loc (mark x) = base (P.loc x)

namespace Marking

variable (a : Marking P H) (V : ArithmeticSystem 2 H n)

def path {x : P.Y} (q : Path (P.loc x) (P.loc x)) :
    Path (H.loc (a.mark x)) (H.loc (a.mark x)) :=
  (q.map a.base.continuous).cast (a.agrees x) (a.agrees x)

def Vertical (x : P.Y) (q : Path (P.loc x) (P.loc x)) : Prop :=
  ∀ t, (q t).val.1 = P.base x

/-- Betti transport from a based loop is the change from the end
of its lift back to the original mark. -/
theorem transport (x : P.Y) (q : Path (P.loc x) (P.loc x)) (hq : Vertical x q) :
    ∃ z, P.co x = P.co z ∧ JoinedIn (P.fiber (P.base x)) x z ∧
      ∃ e, V.betti (a.mark x) (a.mark x) (.mk (a.path q)) =
        V.shift (a.mark z) (a.mark x) e := by
  obtain ⟨u, hu, h₀⟩ := P.cover.exists_path_lifts q.toContinuousMap x q.source
  have e (t) : P.loc (u t) = q t := congrFun hu t
  have h₁ : P.loc (u 1) = P.loc x := (e 1).trans q.target
  let p : Path x (u 1) := ⟨u, h₀, rfl⟩
  have h : H.loc (a.mark (u 1)) = H.loc (a.mark x) := by
    rw [a.agrees, h₁, a.agrees]
  refine ⟨u 1, congrArg Subtype.val h₁.symm, ⟨p, ?_⟩, h, ?_⟩
  · intro t
    change (P.loc (u t)).val.1 = P.base x
    rw [e, hq t]
  · let l := p.map a.mark.continuous
    have eq : (l.map H.loc.continuous).cast rfl h.symm = a.path q := by
      apply Path.ext
      funext t
      change H.loc (a.mark (u t)) = a.base (q t)
      rw [a.agrees, e]
    apply V.betti_lift _ _ _ (.mk l)
    rw [← eq, Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_map]
    exact (Path.Homotopic.Quotient.cast_heq ..).symm

/-- The matrix orbit is taken on each individual line. -/
def Full (x : P.Y) : Prop :=
  Submodule.span ℂ {M | ∃ q : Path (P.loc x) (P.loc x), Vertical x q ∧
    M = loopMatrix V (a.mark x) (a.path q)} = ⊤

/-- Values of a single section, expressed in integer coordinates
in each marking and then compared over the rationals. -/
def Moves (B : Bell P n) (i : B.Name) : Prop :=
  ∀ x z, x ∈ P.landing → P.co x = P.co z → ∀ e,
    (fun j => (B.note i z j : ℚ)) =
      (V.shift (a.mark x) (a.mark z) e).val *ᵥ (fun j => (B.note i x j : ℚ))

theorem spansAt {x : P.Y} (hx : x ∈ P.landing) (full : a.Full V x)
    {B : Bell P n} (i : B.Name) (moves : a.Moves V B i)
    (nz : B.note i x ≠ 0) : B.SpansAt x := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  let v : n → ℚ := fun l => B.note i x l
  have nv : v j ≠ 0 := by
    change (B.note i x j : ℚ) ≠ 0
    exact_mod_cast (show B.note i x j ≠ 0 from hj)
  let S : Set (Matrix n n ℚ) := {M | ∃ q : Path (P.loc x) (P.loc x), Vertical x q ∧
    M = (V.betti (a.mark x) (a.mark x) (.mk (a.path q))).val}
  have span : Submodule.span ℚ S = ⊤ := by
    apply rational_span
    refine top_unique (full.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
  let U := Submodule.span ℚ {w : n → ℚ | ∃ z ∈ P.landing,
    JoinedIn (P.fiber (P.base x)) x z ∧ ∃ i : B.Name, w = fun j => (B.note i z j : ℚ)}
  have all (A : Matrix n n ℚ) : A *ᵥ v ∈ U := by
    have mem := span.ge (Submodule.mem_top (x := A))
    induction mem using Submodule.span_induction with
    | mem M h =>
      obtain ⟨q, hq, rfl⟩ := h
      obtain ⟨z, e, p, hz, move⟩ := a.transport V x q.symm (fun t => hq _)
      have eq : V.betti (a.mark x) (a.mark x) (.mk (a.path q)) =
          V.shift (a.mark x) (a.mark z) hz.symm := by
        rw [V.shift_symm _ _ hz, ← move]
        rw [show Path.Homotopic.Quotient.mk (a.path q.symm) =
          (Path.Homotopic.Quotient.mk (a.path q)).symm from rfl, V.betti_symm, inv_inv]
      have land : z ∈ P.landing := by
        change (P.co z).2 = P.aux (P.co z).1
        rw [← e]
        exact hx
      exact Submodule.subset_span ⟨z, land, p, i, by rw [eq]; exact (moves x z hx e _).symm⟩
    | zero => rw [zero_mulVec]; exact U.zero_mem
    | add A B _ _ h k => rw [add_mulVec]; exact U.add_mem h k
    | smul r A _ h => rw [smul_mulVec]; exact U.smul_mem r h
  refine top_unique fun w _ => ?_
  let A : Matrix n n ℚ := .of fun l => Pi.single j (w l / v j)
  have eq : A *ᵥ v = w := funext fun l => by
    change Pi.single j (w l / v j) ⬝ᵥ v = w l
    rw [single_dotProduct, div_mul_cancel₀ _ nv]
  exact eq ▸ all A

theorem Full.dual {a : Marking P H} {V : ArithmeticSystem 2 H n} {x : P.Y}
    (h : a.Full V x) : a.Full V.dual x := by
  let S := Submodule.span ℂ {M | ∃ q : Path (P.loc x) (P.loc x), Vertical x q ∧
    M = loopMatrix V.dual (a.mark x) (a.path q)}
  have t : ⊤ ≤ S.comap (transposeLinearEquiv _ _ ℂ _).toLinearMap := by
    rw [← show Submodule.span ℂ _ = ⊤ from h, Submodule.span_le]
    rintro _ ⟨q,hq,rfl⟩
    change _ ∈ S
    refine Submodule.subset_span ⟨q.symm, fun t => hq _, ?_⟩
    unfold loopMatrix
    rw [V.dual_betti, Groups.glDual_val,
      show Path.Homotopic.Quotient.mk (a.path q.symm) =
        (Path.Homotopic.Quotient.mk (a.path q)).symm from rfl, V.betti_symm, inv_inv]
    rfl
  refine top_unique fun M _ => ?_
  have r : Mᵀᵀ ∈ S := t (Submodule.mem_top (x := Mᵀ))
  exact r

end Marking
end
end SectionConjecture.LogBound.LegendreBlock
