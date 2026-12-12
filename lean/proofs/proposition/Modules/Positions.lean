import Rows

namespace FixedFubini
open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {m n : ℕ}

def startAfter (b : Bool) (previous : Option (Fin m)) (f : Fin n → Fin m) (i : Fin n) : Prop :=
  if hi : i.val = 0 then
    match previous with
    | none => True
    | some a => ¬ fixedFubiniCompare b a (f i)
  else
    ¬ fixedFubiniCompare b (f ⟨i.val - 1, by omega⟩) (f i)

theorem startAfter_none (b : Bool) (f : Fin n → Fin m) (i : Fin n) :
    startAfter b none f i ↔ fixedFubiniRunStart b f i := by
  by_cases hi : i.val = 0
  · simp [startAfter, fixedFubiniRunStart, hi]
  · rw [startAfter, dite_eq_right hi]
    simp only [fixedFubiniRunStart, hi, false_or]
    constructor
    · intro h
      exact ⟨⟨i.val - 1, by omega⟩, by simp; omega, h⟩
    · rintro ⟨j, hj, h⟩
      have hje : j = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
      simpa only [← hje] using h

theorem startAfter_succ (b : Bool) (p : Option (Fin m)) (f : Fin (n + 1) → Fin m)
    (i : Fin n) :
    startAfter b p f i.succ ↔
      startAfter b (some (f 0)) (fun j => f j.succ) i := by
  unfold startAfter
  rw [dite_eq_right (by simp : (i.succ : Fin (n + 1)).val ≠ 0)]
  simp only [Fin.val_succ, Nat.add_sub_cancel]
  by_cases hz : i.val = 0
  · rw [dite_eq_left hz]
    have h : (⟨i.val, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext hz
    simp only [h]
  · rw [dite_eq_right hz]
    have h : (⟨i.val, by omega⟩ : Fin (n + 1)) =
        (⟨i.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    simp only [h]

noncomputable def selected (b : Bool) (p : Option (Fin m)) (f : Fin n → Fin m) :
    List (Fin n) := by
  classical
  exact (List.finRange n).filter fun i => decide (startAfter b p f i)

open Classical in
theorem selected_succ (b : Bool) (p : Option (Fin m)) (f : Fin (n + 1) → Fin m) :
    selected b p f =
      (if startAfter b p f 0 then [0] else []) ++
        (selected b (some (f 0)) (fun i => f i.succ)).map Fin.succ := by
  classical
  unfold selected
  rw [List.finRange_succ]
  simp only [List.filter_cons, List.filter_map]
  have hfilter : (fun i : Fin n => decide (startAfter b p f i.succ)) =
      fun i : Fin n => decide (startAfter b (some (f 0)) (fun j => f j.succ) i) := by
    funext i
    exact congrArg (fun q : Prop => @decide q (Classical.propDecidable q))
      (propext (startAfter_succ b p f i))
  simp only [Function.comp_def, hfilter]
  by_cases h : startAfter b p f 0 <;> simp [h]

def leadersFrom (b : Bool) (p : Option (Fin m)) (w : List (Fin m)) : List (Fin m) :=
  match p with
  | none => leaders (mode b) w
  | some a => cuts (mode b) a w

theorem selected_values (b : Bool) (p : Option (Fin m)) (f : Fin n → Fin m) :
    (selected b p f).map f = leadersFrom b p (List.ofFn f) := by
  classical
  induction n generalizing p with
  | zero => simp [selected, leadersFrom, leaders, cuts]; cases p <;> rfl
  | succ n ih =>
    rw [selected_succ, List.ofFn_succ, List.map_append, List.map_map]
    simp only [Function.comp_def, ih]
    cases p with
    | none => simp [startAfter, leadersFrom, leaders]
    | some a =>
      have he : startAfter b (some a) f 0 ↔ ¬ fixedFubiniCompare b a (f 0) := by simp [startAfter]
      by_cases h : fixedFubiniCompare b a (f 0)
      · simp [he, h, leadersFrom, cuts, mode_rel]
      · simp [he, h, leadersFrom, cuts, mode_rel]

open Classical in
theorem card_positions (q : Fin n → Prop) [DecidablePred q] :
    (Finset.univ.filter q).card =
      ((List.finRange n).filter (fun i => decide (q i))).length := by
  let l := (List.finRange n).filter (fun i => decide (q i))
  have he : l.toFinset = Finset.univ.filter q := by
    ext i
    simp [l]
  rw [← he, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]

open Classical in
theorem card_letter (f : Fin n → Fin m) (x : Fin m) :
    (Finset.univ.filter (fun i => f i = x)).card = (List.ofFn f).count x := by
  rw [card_positions, List.count_eq_length_filter, List.ofFn_eq_map, List.filter_map,
    List.length_map]
  congr 2

theorem count_run_heads {α : Type*} (rows : List (List α)) (h : [] ∉ rows) :
    (rows.filterMap List.head?).length = rows.length := by
  rw [List.length_filterMap_eq_countP]
  refine List.countP_eq_length.mpr ?_
  intro row hr
  exact List.isSome_head?.mpr (fun he => h (he ▸ hr))

theorem mem_selected (b : Bool) (f : Fin n → Fin m) (i : Fin n) :
    i ∈ selected b none f ↔ fixedFubiniRunStart b f i := by
  simp [selected, List.mem_finRange, startAfter_none]

theorem selected_heads (b : Bool) (f : Fin n → Fin m) :
    (selected b none f).map f = (runs (mode b) (List.ofFn f)).filterMap List.head? :=
  (selected_values b none f).trans (leaders_eq_run_heads _ _)

open Classical in
theorem card_runs (b : Bool) (f : Fin n → Fin m) :
    (Finset.univ.filter (fixedFubiniRunStart b f)).card =
      (runs (mode b) (List.ofFn f)).length := by
  have he : (Finset.univ.filter (fixedFubiniRunStart b f)) = (selected b none f).toFinset := by
    ext i
    simp [mem_selected]
  have hn : (selected b none f).Nodup := (List.nodup_finRange _).filter _
  rw [he, List.toFinset_card_of_nodup hn]
  rw [← List.length_map (f := f), selected_heads]
  exact count_run_heads _ (List.nil_notMem_splitBy _ _)

theorem leaders_flattened (wl wr : Bool) (f : Fin n → Fin m) :
    (∀ i j, i < j → fixedFubiniRunStart wr f i →
      fixedFubiniRunStart wr f j → fixedFubiniCompare wl (f i) (f j)) ↔
    Flattened (mode wr) (mode wl) (List.ofFn f) := by
  unfold Flattened
  rw [← selected_heads]
  have hpair (xs : List (Fin m)) : xs.IsChain ((mode wl).rel) ↔ xs.Pairwise ((mode wl).rel) := by
    cases wl <;> simp only [mode, OrderMode.rel, List.isChain_iff_pairwise]
  rw [hpair, List.pairwise_map]
  simp only [← mem_selected wr f, ← mode_rel wl]
  have hs : (selected wr none f).Pairwise (· < ·) := (finRange_pairwise_lt n).filter _
  rw [List.pairwise_iff_getElem] at hs ⊢
  constructor
  · intro h i j hi hj hij
    exact h _ _ (hs i j hi hj hij) (List.getElem_mem hi) (List.getElem_mem hj)
  · intro h i j hij hi hj
    obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
    obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hj
    have hab : a < b := by
      by_contra hn
      rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hlt | rfl
      · exact (not_lt_of_gt (hs b a hb ha hlt)) hij
      · exact (lt_irrefl _) hij
    exact h a b ha hb hab

end FixedFubini
