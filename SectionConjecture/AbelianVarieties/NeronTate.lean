import SectionConjecture.AbelianVarieties.Points
import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Weil and Néron–Tate heights on an abelian variety

Let `G` be an abelian variety over `k`, `L` a line bundle on `G` and
`s : σ → G.sch.left.Raw` a finite family of sections generating `L`
(`OAI.NumberTheory.Transcendence.LineBundle.Generates`). They define a morphism
`φ = hs.hom : G → ℙ^σ` with homogeneous coordinates `s`, and `φ^* O(1) ≅ L`.

* `AV.weilHeight s y` is the absolute logarithmic Weil height of `φ(y)`, that is
  openai/math's `Arith.projectiveHeight` of the homogeneous coordinates
  `(s i (y))ᵢ`. It is a Weil height `h_L` for `L`.
* `AV.neronTate s y` is Tate's limit `lim_n h_L(2ⁿ y) / 4ⁿ`. It is the quadratic
  part of the Néron–Tate height `ĥ_L`, namely `ĥ_{L ⊗ [-1]^* L} / 2`.

Both are meaningful only for points with algebraic coordinates over a number field;
elsewhere they are junk values. The facts about the limit are standard results, in
`SectionConjecture.Standard.NeronTateLimit`. Sections `s` for which `φ` is a closed
immersion exist by `SectionConjecture.Standard.AbVar.isProjective`.
-/

open CategoryTheory Limits AlgebraicGeometry SAV OAI.NumberTheory.Transcendence Filter

namespace SectionConjecture.AV

noncomputable section

variable {k : Type} [Field k] {G : AbVar k}
variable {K : Type} [Field K] [Algebra k K]
variable {σ : Type}

/-- A `K`-point of `G`, as a `K`-valued point of the underlying scheme. -/
def schemePt (y : G.Point K) : G.sch.left.pt K :=
  ⟨(Additive.toMul y).left⟩

variable [CharZero K]

/-- The Weil height of `y` relative to the sections `s`: the absolute logarithmic
height of the projective point with homogeneous coordinates `(s i (y))ᵢ`. -/
def weilHeight (s : σ → G.sch.left.Raw) (y : G.Point K) : ℝ :=
  Arith.projectiveHeight fun i => (schemePt y).eval (s i)

/-- The quadratic part of the Néron–Tate height relative to the sections `s`,
defined by Tate's limit `lim_n h(2ⁿ y) / 4ⁿ` of the Weil height `h = weilHeight s`. -/
def neronTate (s : σ → G.sch.left.Raw) (y : G.Point K) : ℝ :=
  limUnder atTop fun n : ℕ => weilHeight s ((2 ^ n : ℕ) • y) / 4 ^ n

theorem weilHeight_nonneg (s : σ → G.sch.left.Raw) (y : G.Point K) :
    0 ≤ weilHeight s y :=
  Arith.projectiveHeight_nonneg _

/-- Where Tate's limit converges, the quadratic part is nonnegative. -/
theorem neronTate_nonneg {s : σ → G.sch.left.Raw} {y : G.Point K}
    (h : Tendsto (fun n : ℕ => weilHeight s ((2 ^ n : ℕ) • y) / 4 ^ n) atTop
      (nhds (neronTate s y))) :
    0 ≤ neronTate s y :=
  ge_of_tendsto' h fun _ => div_nonneg (weilHeight_nonneg _ _) (by positivity)

end

end SectionConjecture.AV
