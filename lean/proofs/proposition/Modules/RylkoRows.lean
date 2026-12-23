import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fintype.Card
import Target

private abbrev RowEdge (w : ℕ) := Fin w × Fin 4
private abbrev TileEdge (w : ℕ) := Fin w × RowEdge w

noncomputable def rowTiles {w : ℕ} (E : Finset (TileEdge w)) (i : Fin w) :
    Finset (RowEdge w) :=
  Finset.univ.filter fun e => (i, e) ∈ E

noncomputable def combineRows {w : ℕ} (R : Fin w → Finset (RowEdge w)) : Finset (TileEdge w) :=
  Finset.univ.filter fun e => e.2 ∈ R e.1

@[simp] theorem rowTiles_combineRows {w : ℕ} (R : Fin w → Finset (RowEdge w)) (i : Fin w) :
    rowTiles (combineRows R) i = R i := by
  ext e
  simp [rowTiles, combineRows]

@[simp] theorem combineRows_rowTiles {w : ℕ} (E : Finset (TileEdge w)) :
    combineRows (rowTiles E) = E := by
  ext e
  simp [rowTiles, combineRows]

def rowEmbedding {w : ℕ} (i : Fin w) : RowEdge w ↪ TileEdge w :=
  ⟨fun e => (i, e), fun _ _ h => congrArg Prod.snd h⟩

private theorem mem_row_map {w : ℕ} {i r : Fin w} {e : RowEdge w} {E : Finset (RowEdge w)} :
    (r, e) ∈ E.map (rowEmbedding i) ↔ r = i ∧ e ∈ E := by
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change (i, a) = (r, e) at he
    obtain ⟨he₁, he₂⟩ := Prod.mk.inj he
    exact ⟨he₁.symm, he₂ ▸ ha⟩
  · rintro ⟨rfl, he⟩
    exact ⟨e, he, rfl⟩

noncomputable def currentRowCover {w : ℕ} (R : Finset (RowEdge w)) (j : Fin w) :
    Finset (RowEdge w) := by
  classical
  exact R.filter (fun e => e.1 = j ∨ (e.2.val = 0 ∧ rylkoStep w e.1.val e.2 = j.val))

noncomputable def outgoingRowCover {w : ℕ} (R : Finset (RowEdge w)) (j : Fin w) :
    Finset (RowEdge w) := by
  classical
  exact R.filter (fun e => e.2.val ≠ 0 ∧ rylkoStep w e.1.val e.2 = j.val)

private theorem to_prev_iff {w : ℕ} [NeZero w] (hw : 1 < w) (i r : Fin w) :
    i.val = (r.val + 1) % w ↔ r = i - 1 := by
  have hv : (r + 1).val = (r.val + 1) % w := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt hw]
  rw [← hv, ← Fin.ext_iff, eq_comm, eq_sub_iff_add_eq]

theorem rylko_incident_split {w : ℕ} [NeZero w] (hw : 1 < w)
    (i j r c : Fin w) (d : Fin 4) :
    rylkoIncident (r, c, d) i j ↔
      (r = i ∧ (c = j ∨ (d.val = 0 ∧ rylkoStep w c.val d = j.val))) ∨
      (r = i - 1 ∧ d.val ≠ 0 ∧ rylkoStep w c.val d = j.val) := by
  unfold rylkoIncident
  dsimp only
  by_cases h : d.val = 0
  · simp only [h, ite_true, true_and]
    rw [← Fin.ext_iff, ← Fin.ext_iff]
    tauto
  · simp only [h, ite_false, false_and, or_false]
    rw [to_prev_iff hw i r, ← Fin.ext_iff, ← Fin.ext_iff]
    tauto

noncomputable def allCovering {w : ℕ} (E : Finset (TileEdge w)) (i j : Fin w) :
    Finset (TileEdge w) := by
  classical
  exact E.filter (fun e => rylkoIncident e i j)

theorem allCovering_split {w : ℕ} [NeZero w] (hw : 1 < w)
    (R : Fin w → Finset (RowEdge w)) (i j : Fin w) :
    allCovering (combineRows R) i j =
      (currentRowCover (R i) j).map (rowEmbedding i) ∪
        (outgoingRowCover (R (i - 1)) j).map (rowEmbedding (i - 1)) := by
  classical
  ext e
  obtain ⟨r, c, d⟩ := e
  simp only [allCovering, Finset.mem_filter, combineRows, Finset.mem_univ, true_and, Finset.mem_union,
    mem_row_map, currentRowCover, outgoingRowCover, rylko_incident_split hw]
  constructor
  · rintro ⟨he, ⟨rfl, hh⟩ | ⟨rfl, hh⟩⟩
    · exact Or.inl ⟨rfl, he, hh⟩
    · exact Or.inr ⟨rfl, he, hh⟩
  · rintro (⟨rfl, he, hh⟩ | ⟨rfl, he, hh⟩)
    · exact ⟨he, Or.inl ⟨rfl, hh⟩⟩
    · exact ⟨he, Or.inr ⟨rfl, hh⟩⟩

private theorem prev_distinct {w : ℕ} [NeZero w] (hw : 1 < w) (i : Fin w) : i ≠ i - 1 := by
  intro h
  have hi : ((0 : Fin w) = 1) := add_left_cancel
    (by simpa only [add_zero] using (eq_sub_iff_add_eq.mp h).symm)
  have hv := congrArg Fin.val hi
  simp [Nat.mod_eq_of_lt hw] at hv

theorem allCovering_card_split {w : ℕ} [NeZero w] (hw : 1 < w)
    (R : Fin w → Finset (RowEdge w)) (i j : Fin w) :
    (allCovering (combineRows R) i j).card =
      (currentRowCover (R i) j).card + (outgoingRowCover (R (i - 1)) j).card := by
  classical
  rw [allCovering_split hw, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  rintro ⟨r,e⟩ hcur hout
  exact prev_distinct hw i ((mem_row_map.mp hcur).1.symm.trans (mem_row_map.mp hout).1)

theorem tiling_iff_cell_count {w : ℕ} (E : Finset (TileEdge w)) :
    rylkoTiling w E ↔ ∀ i j : Fin w, (allCovering E i j).card = 1 := by
  classical
  unfold rylkoTiling
  constructor
  · intro hx i j
    obtain ⟨e, he, hunique⟩ := hx i j
    apply Finset.card_eq_one.mpr
    refine ⟨e, ?_⟩
    ext x
    simpa [allCovering] using
      (show (x ∈ E ∧ rylkoIncident x i j) ↔ x = e from ⟨hunique x, fun h => h.symm ▸ he⟩)
  · intro hx i j
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp (hx i j)
    refine ⟨e, ?_, ?_⟩
    · have hm : e ∈ allCovering E i j := by rw [he]; simp
      simpa [allCovering] using hm
    · intro x hx'
      have hm : x ∈ allCovering E i j := by simpa [allCovering] using hx'
      rwa [he, Finset.mem_singleton] at hm

open scoped BigOperators

private theorem card_row_filter {α : Type} [DecidableEq α] (R : Finset α)
    (p : α → Prop) [DecidablePred p] :
    Nat.card {e : α // e ∈ R ∧ p e} = (R.filter p).card := by
  let e : {a : α // a ∈ R ∧ p a} ≃ ↥(R.filter p) :=
    Equiv.subtypeEquivRight (fun _ => Finset.mem_filter.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem row_valid_iff {w : ℕ} (F T : Finset (Fin w)) (R : Finset (Fin w × Fin 4)) :
    rylkoRow F T R ↔
      (∀ j : Fin w, (currentRowCover R j).card = if j ∈ F then 0 else 1) ∧
      (∀ j : Fin w, (outgoingRowCover R j).card = if j ∈ T then 1 else 0) := by
  classical
  unfold rylkoRow
  simp only [currentRowCover, outgoingRowCover, card_row_filter]

abbrev RylkoCycle (w : ℕ) [NeZero w] :=
  Σ F : Fin w → Finset (Fin w), ∀ i : Fin w,
    {R : Finset (Fin w × Fin 4) // rylkoRow (F i) (F (i + 1)) R}

private noncomputable def rowStatus {w : ℕ} [NeZero w]
    (R : Fin w → Finset (Fin w × Fin 4)) (i : Fin w) : Finset (Fin w) :=
  Finset.univ.filter fun j => 0 < (outgoingRowCover (R (i - 1)) j).card

private theorem mem_rowStatus {w : ℕ} [NeZero w] (R : Fin w → Finset (Fin w × Fin 4))
    (i j : Fin w) :
    j ∈ rowStatus R i ↔ 0 < (outgoingRowCover (R (i - 1)) j).card := by
  simp [rowStatus]

noncomputable def tilingToCycle {w : ℕ} [NeZero w] (hw : 1 < w)
    (E : {E : Finset (Fin w × Fin w × Fin 4) // rylkoTiling w E}) : RylkoCycle w := by
  let R := rowTiles E.val
  have cells (i j : Fin w) :
      (currentRowCover (R i) j).card + (outgoingRowCover (R (i - 1)) j).card = 1 := by
    rw [← allCovering_card_split hw, show combineRows R = E.val from combineRows_rowTiles _]
    exact (tiling_iff_cell_count E.val).mp E.property i j
  refine ⟨rowStatus R, fun i => ⟨R i, ?_⟩⟩
  apply (row_valid_iff _ _ _).mpr
  constructor
  · intro j
    have h := cells i j
    simp only [mem_rowStatus]
    split <;> omega
  · intro j
    have h := cells (i + 1) j
    simp only [add_sub_cancel_right] at h
    simp only [mem_rowStatus, add_sub_cancel_right]
    split <;> omega

noncomputable def cycleToTiling {w : ℕ} [NeZero w] (hw : 1 < w)
    (C : RylkoCycle w) : {E : Finset (Fin w × Fin w × Fin 4) // rylkoTiling w E} := by
  let R : Fin w → Finset (Fin w × Fin 4) := fun i => (C.2 i).val
  refine ⟨combineRows R, (tiling_iff_cell_count _).mpr ?_⟩
  intro i j
  rw [allCovering_card_split hw]
  have hcur := (row_valid_iff _ _ _).mp (C.2 i).property
  have hprev := (row_valid_iff _ _ _).mp (C.2 (i - 1)).property
  change (currentRowCover (C.2 i).val j).card + (outgoingRowCover (C.2 (i - 1)).val j).card = 1
  rw [hcur.1 j, hprev.2 j, sub_add_cancel]
  split <;> rfl

private theorem cycle_ext {w : ℕ} [NeZero w] {C D : RylkoCycle w}
    (hF : C.1 = D.1) (hR : ∀ i, (C.2 i).val = (D.2 i).val) : C = D := by
  obtain ⟨F, R⟩ := C
  obtain ⟨F', R'⟩ := D
  change F = F' at hF
  change ∀ i, (R i).val = (R' i).val at hR
  subst F'
  congr
  funext i
  exact Subtype.ext (hR i)

noncomputable def tilingEquivCycle {w : ℕ} [NeZero w] (hw : 1 < w) :
    {E : Finset (Fin w × Fin w × Fin 4) // rylkoTiling w E} ≃ RylkoCycle w where
  toFun := tilingToCycle hw
  invFun := cycleToTiling hw
  left_inv E := Subtype.ext (combineRows_rowTiles E.val)
  right_inv C := by
    apply cycle_ext
    · funext i
      ext j
      change j ∈ rowStatus (rowTiles (combineRows (fun t => (C.2 t).val))) i ↔ j ∈ C.1 i
      have ho := ((row_valid_iff _ _ _).mp (C.2 (i - 1)).property).2 j
      rw [mem_rowStatus, rowTiles_combineRows, ho]
      simp only [sub_add_cancel]
      by_cases hj : j ∈ C.1 i <;> simp [hj]
    · intro i
      exact rowTiles_combineRows (fun t => (C.2 t).val) i

theorem row_cycle_card {w : ℕ} [NeZero w] :
    Nat.card (RylkoCycle w) =
      ∑ F : Fin w → Finset (Fin w), ∏ i : Fin w, rylkoTransfer w (F i) (F (i + 1)) := by
  classical
  unfold RylkoCycle
  simp only [Nat.card_sigma, Nat.card_pi, rylkoTransfer]
