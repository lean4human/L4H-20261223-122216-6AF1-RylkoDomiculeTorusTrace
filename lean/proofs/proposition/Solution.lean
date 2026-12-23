import Target
import MatrixCycle
import RylkoRows

open scoped BigOperators

private theorem empty_torus : rylkoTorus 0 = 1 := by
  let Board := {E : Finset (Fin 0 × Fin 0 × Fin 4) // rylkoTiling 0 E}
  have : Nonempty Board := ⟨⟨∅, fun i => Fin.elim0 i⟩⟩
  have : Subsingleton Board := by
    constructor
    rintro ⟨E, hE⟩ ⟨D, hD⟩
    apply Subtype.ext
    ext e
    exact Fin.elim0 e.1
  exact Nat.card_unique

private theorem trace_zero_width : Matrix.trace ((rylkoTransfer 0) ^ 0) = 1 := by
  rw [pow_zero, Matrix.trace_one]
  decide +kernel

private theorem trace_tiling_count {w : ℕ} (hw : 1 < w) :
    Nat.card {E : Finset (Fin w × Fin w × Fin 4) // rylkoTiling w E} =
      Matrix.trace ((rylkoTransfer w) ^ w) := by
  classical
  have : NeZero w := ⟨by omega⟩
  calc
    _ = Nat.card (RylkoCycle w) := Nat.card_congr (tilingEquivCycle hw)
    _ = ∑ F : Fin w → Finset (Fin w), ∏ i : Fin w, rylkoTransfer w (F i) (F (i + 1)) :=
      row_cycle_card
    _ = _ := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show w ≠ 0 from by omega)
      exact (matrix_trace_sum_cycles (rylkoTransfer (k + 1)) k).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  cases n with
  | zero => exact empty_torus.trans trace_zero_width.symm
  | succ n => exact trace_tiling_count (w := 2 * (n + 1)) (by omega)
