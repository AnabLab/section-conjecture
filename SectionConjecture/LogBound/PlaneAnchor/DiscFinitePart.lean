import SectionConjecture.LogBound.PlaneAnchor.WeightedPack
import SectionConjecture.LogBound.PlaneAnchor.ArcEndpoints
import SectionConjecture.LogBound.PlaneAnchor.DiscReturn

/-!
# Finite parts of exterior legs

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721. The primitive
differences in a regular block are the ones used in the comparison
chain. Evaluate their weighted sum on the original central arc. The
subsequent packing of blocks preserves the integral in the original
parameter, including when a cut is repeated or a leg is reversed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open MeasureTheory MvPolynomial Set
open scoped unitInterval

variable {J : Type} [Fintype J]

namespace Arc.Chain

variable {γ : I → ℂ × ℂ} {f P Q D : MvPolynomial (Fin 2) ℂ}
    {clock : I → ℝ} {xy : ℝ → Fin 2 → ℂ}

/-- The original clock may pause or run backwards. The reference
vertices used by the period block give precisely the values entering
the chord formula for the integral. -/
theorem weighted_periodBlock {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {F : X × ℂ × ℂ → ℂ} {p q : X} {A : J → X × ℂ × ℂ → ℂ} {w : X → ℂ}
    (H : Chain F A w p q γ)
    {V V' : Fin (H.n + 1) → X → ℂ × ℂ} (hV : H.Vertices p V) (hV' : H.Vertices q V')
    (agree : ∀ i : Fin H.n, ∀ j, let M := H.pair (H.centre i)
      M.left.value (V i.castSucc) (V i.succ) j p =
        M.right.value (V' i.castSucc) (V' i.succ) j q)
    (v : J → ℂ)
    (he : ∀ z : ℂ × ℂ, F (q,z) = eval ![z.1, z.2] f)
    (hA : ∀ z : ℂ × ℂ, (∑ j, A j (q,z) * v j) =
      eval ![z.1, z.2] (P * pderiv 1 f - Q * pderiv 0 f + D * f))
    (hs : Continuous clock)
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (range clock))
    (hg : ∀ s, (xy (clock s) 0, xy (clock s) 1) = γ s)
    (hf : ∀ s, F (q,γ s) = 0) :
    let G := fun t => eval (xy t) P * deriv (fun u => xy u 0) t +
      eval (xy t) Q * deriv (fun u => xy u 1) t
    IntervalIntegrable G volume (clock 0) (clock 1) ∧
      (fun j => (H.periodBlock (v' := V') hV agree).total j q) ⬝ᵥ v =
        ∫ t in clock 0..clock 1, G t := by
  obtain ⟨hi, hv⟩ := H.weighted_integral hV' v he hA hs hc hg hf
  exact ⟨hi, hv.symm⟩

/-- On the common face use the reference polynomial equation and the
identity of numerators. The moving expansion and the affine clock still
belong to the same block, with all original cuts and vertices. -/
theorem PairedVertices.weighted_block {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : Node.Pencil S G} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ} {p : S} {g : G}
    {H : Chain F.equation B (fun y => y.2.2) (p,g,0) (p,0,0) γ}
    {a b : Endpoint F p g} (R : H.PairedVertices a b)
    (v : J → ℂ) {col : J → MvPolynomial (Fin 2) ℂ}
    (he : ∀ z : ℂ × ℂ, F.central (p,z) = eval ![z.1, z.2] f)
    (hcol : ∀ j (z : ℂ × ℂ), B j ((p,0,0),z) = eval ![z.1, z.2] (col j))
    (eq : (∑ j, MvPolynomial.C (v j) * col j) =
      P * pderiv 1 f - Q * pderiv 0 f + D * f)
    (hs : Continuous clock)
    (hc : ContDiffOn ℝ 1 (fun t => (xy t 0, xy t 1)) (range clock))
    (hg : ∀ s, (xy (clock s) 0, xy (clock s) 1) = γ s)
    (hf : ∀ s, F.central (p,γ s) = 0) :
    let h := fun t => eval (xy t) P * deriv (fun u => xy u 0) t +
      eval (xy t) Q * deriv (fun u => xy u 1) t
    IntervalIntegrable h volume (clock 0) (clock 1) ∧
      (fun j => R.block.total j (p,0,0)) ⬝ᵥ v = ∫ t in clock 0..clock 1, h t :=
  H.weighted_periodBlock R.moving R.reference R.agree v
    (fun z => (F.equation_face p 0 z).trans (he z))
    (weighted_columns v (A := fun j z => B j ((p,0,0),z)) hcol eq)
    hs hc hg (fun s => (F.equation_face p 0 _).trans (hf s))

end Arc.Chain

end SectionConjecture.LogBound.PlaneAnchor
