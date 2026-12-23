import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.Tuple.Basic

open scoped BigOperators

def pathWeight {S : Type*} (A : Matrix S S ℕ) {n : ℕ} (a b : S) (middle : Fin n → S) : ℕ :=
  ∏ i : Fin (n + 1), A (@Fin.cons n (fun _ => S) a middle i) (@Fin.snoc n (fun _ => S) middle b i)

private theorem pathWeight_cons {S : Type*} (A : Matrix S S ℕ) {n : ℕ}
    (a b c : S) (middle : Fin n → S) :
    pathWeight A a b (Fin.cons c middle) = A a c * pathWeight A c b middle := by
  rw [pathWeight, Fin.prod_univ_succ, ← Fin.cons_snoc_eq_snoc_cons]
  simp [pathWeight]

theorem matrix_pow_sum_paths {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℕ) (n : ℕ) (a b : S) :
    (A ^ (n + 1)) a b = ∑ middle : Fin n → S, pathWeight A a b middle := by
  induction n generalizing a with
  | zero => simp [pathWeight, Fin.snoc_zero]
  | succ n ih =>
    calc
      _ = ∑ p : S × (Fin n → S), A a p.1 * pathWeight A p.1 b p.2 := by
        rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
        simp_rw [ih, Finset.mul_sum]
      _ = _ := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => S)) _ _ ?_
        rintro ⟨c, middle⟩
        exact (pathWeight_cons A a b c middle).symm

private theorem cycle_snoc {S : Type*} {n : ℕ} (a : S) (middle : Fin n → S) :
    ∀ i : Fin (n + 1), @Fin.cons n (fun _ => S) a middle (i + 1) = @Fin.snoc n (fun _ => S) middle a i := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have h : Fin.last n + 1 = (0 : Fin (n + 1)) := by
      apply Fin.ext
      simp
    rw [h]
    simp
  | cast i =>
    have h : i.castSucc + 1 = i.succ := by
      apply Fin.ext
      have hn : 1 < n + 1 := by have := i.isLt; omega
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hn]
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)
    simp [h]

theorem matrix_trace_sum_cycles {S : Type*} [Fintype S] [DecidableEq S]
    (A : Matrix S S ℕ) (n : ℕ) :
    Matrix.trace (A ^ (n + 1)) =
      ∑ f : Fin (n + 1) → S, ∏ i : Fin (n + 1), A (f i) (f (i + 1)) := by
  calc
    _ = ∑ p : S × (Fin n → S), pathWeight A p.1 p.1 p.2 := by
      rw [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, matrix_pow_sum_paths]
    _ = _ := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => S)) _ _ ?_
      rintro ⟨a, middle⟩
      simp [pathWeight, cycle_snoc]
