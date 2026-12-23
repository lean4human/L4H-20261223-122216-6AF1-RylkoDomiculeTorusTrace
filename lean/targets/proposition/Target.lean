import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

def rylkoStep (w j : ℕ) (d : Fin 4) : ℕ :=
  if d.val = 0 then (j + 1) % w
  else if d.val = 1 then (j + w - 1) % w
  else if d.val = 2 then j
  else (j + 1) % w

def rylkoIncident {w : ℕ} (e : Fin w × Fin w × Fin 4) (i j : Fin w) : Prop :=
  let r := e.1.val
  let c := e.2.1.val
  let d := e.2.2
  (i.val = r ∧ j.val = c) ∨
    (i.val = (if d.val = 0 then r else (r + 1) % w) ∧ j.val = rylkoStep w c d)

def rylkoTiling (w : ℕ) (E : Finset (Fin w × Fin w × Fin 4)) : Prop :=
  ∀ i j : Fin w, ∃! e, e ∈ E ∧ rylkoIncident e i j

noncomputable def rylkoTorus (n : ℕ) : ℕ :=
  Nat.card {E : Finset (Fin (2 * n) × Fin (2 * n) × Fin 4) // rylkoTiling (2 * n) E}

def rylkoRow {w : ℕ} (F T : Finset (Fin w)) (R : Finset (Fin w × Fin 4)) : Prop :=
  (∀ j : Fin w,
    Nat.card {e : Fin w × Fin 4 // e ∈ R ∧
      (e.1 = j ∨ (e.2.val = 0 ∧ rylkoStep w e.1.val e.2 = j.val))} =
      if j ∈ F then 0 else 1) ∧
  (∀ j : Fin w,
    Nat.card {e : Fin w × Fin 4 // e ∈ R ∧ e.2.val ≠ 0 ∧
      rylkoStep w e.1.val e.2 = j.val} = if j ∈ T then 1 else 0)

noncomputable def rylkoTransfer (w : ℕ) : Matrix (Finset (Fin w)) (Finset (Fin w)) ℕ :=
  fun F T => Nat.card {R : Finset (Fin w × Fin 4) // rylkoRow F T R}

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, rylkoTorus n = Matrix.trace ((rylkoTransfer (2 * n)) ^ (2 * n))
