import SectionConjecture.LogBound.FullRows.PositiveAt

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open PadicSchanuel.LocalWeights Schanuel Schanuel.Presentation Schanuel.Window
open Schanuel.Pairing Pivot

/-- The positive receiver reads only the evaluated tuple. In particular the
ambient torus and the slot and winding assignments may all change together. -/
theorem RowData.PositiveAt.congr_tuple [HasFullValueGroup]
    {p N N' : ℕ} [Fact p.Prime] {J K : Type} [Field K] [NumberField K] [Fintype J]
    {d : RowData J K} {q : ℝ} {box : DenseValueField} {E : LocalPriceExtension p}
    {σ : K →+* ℂ_[p]} {x x' : J → ℂ_[p]} {wind wind' : J → ℕ}
    {slot : J → Fin N} {slot' : J → Fin N'} {θ : ℝ}
    {Pr : NonarchimedeanPrice ℂ_[p] θ} {z : UnitGrid.Torus p N} {z' : UnitGrid.Torus p N'}
    {value : ℝ} (hp : d.PositiveAt q box E σ x wind slot Pr z value)
    (h : (fun j => x j * ReceiverRows.restrict slot z j ^ wind j) =
      (fun j => x' j * ReceiverRows.restrict slot' z' j ^ wind' j)) :
    d.PositiveAt q box E σ x' wind' slot' Pr z' value := by
  let : Nonempty (Rows d.u d.v) := ⟨Sum.inl none⟩
  obtain ⟨y, w, hw, hs, hv⟩ := hp
  refine ⟨y, w, hw, hs, hv.trans ?_⟩
  unfold Hubs.Row.limit
  apply iInf_congr
  intro t
  refine (ReceiverRows.row_value (d.mark true q).test y σ w x wind slot hw Pr z t).trans ?_
  refine Eq.trans ?_ (ReceiverRows.row_value (d.mark true q).test y σ w x' wind' slot' hw Pr z' t).symm
  rw [h]

end SectionConjecture.LogBound.FullRows
