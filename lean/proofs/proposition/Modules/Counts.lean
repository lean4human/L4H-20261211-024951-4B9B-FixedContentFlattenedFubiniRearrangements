import Recurrence
import Positions
import WordPaths

namespace FixedFubini
open D5.S3.Combinatorics.FlattenedFubini.RunTransfer
open Finset

variable {m : ℕ}

abbrev Word (c : Fin m → ℕ) := Fin (∑ i, c i) → Fin m

def counted (wl wr : Bool) (c : Fin m → ℕ) (f : Word c) : Prop :=
  (∀ a, (Finset.univ.filter (fun i => f i = a)).card = c a) ∧
  (∀ i j, i < j → fixedFubiniRunStart wr f i → fixedFubiniRunStart wr f j →
    fixedFubiniCompare wl (f i) (f j))

noncomputable def runNumber (wr : Bool) (c : Fin m → ℕ) (f : Word c) : ℕ := by
  classical
  exact (Finset.univ.filter (fixedFubiniRunStart wr f)).card

theorem counted_iff (wl wr : Bool) (c : Fin m → ℕ) (f : Word c) :
    counted wl wr c f ↔
      (∀ a, (List.ofFn f).count a = c a) ∧ Flattened (mode wr) (mode wl) (List.ofFn f) := by
  unfold counted
  simp only [card_letter, leaders_flattened]

theorem runNumber_eq (wr : Bool) (c : Fin m → ℕ) (f : Word c) :
    runNumber wr c f = (runs (mode wr) (List.ofFn f)).length :=
  card_runs wr f

noncomputable def wordPathEquiv (wl wr : Bool) (c : Fin m → ℕ) (k : ℕ) :
    {f : Word c // counted wl wr c f ∧ runNumber wr c f = k} ≃ Path wl wr c k none := by
  let toRows : {f : Word c // counted wl wr c f ∧ runNumber wr c f = k} →
      Path wl wr c k none := fun x =>
    ⟨runs (mode wr) (List.ofFn x.val), by
      have hg := (counted_iff wl wr c _).mp x.property.1
      have hjoin := ((maximal_runs_iff (mode wr) (List.ofFn x.val) _).mp rfl).1
      exact ⟨(runNumber_eq wr c _).symm.trans x.property.2, fun a => hjoin ▸ hg.1 a,
        fits_of_word hg.2⟩⟩
  apply Equiv.ofBijective toRows
  constructor
  · intro x y h
    have hx := ((maximal_runs_iff (mode wr) (List.ofFn x.val) _).mp rfl).1
    have hy := ((maximal_runs_iff (mode wr) (List.ofFn y.val) _).mp rfl).1
    have hr := congrArg (fun z : Path wl wr c k none => z.val.flatten) h
    apply Subtype.ext
    exact List.ofFn_injective (hx.trans (hr.trans hy.symm))
  · intro rows
    have hlen : rows.val.flatten.length = ∑ i, c i := by
      rw [length_eq_sum_count]
      exact Finset.sum_congr rfl (fun i _ => rows.property.2.1 i)
    let f : Word c := fun i => rows.val.flatten.get (Fin.cast hlen.symm i)
    have hf : List.ofFn f = rows.val.flatten := by
      apply List.ext_get ((List.length_ofFn).trans hlen.symm)
      intro i hi hj
      rw [List.get_ofFn]
      rfl
    have hr := fits_runs rows.property.2.2
    have hc : counted wl wr c f := (counted_iff wl wr c _).mpr (by
      rw [hf]
      exact ⟨rows.property.2.1, fits_flattened rows.property.2.2⟩)
    have hk : runNumber wr c f = k := by rw [runNumber_eq, hf, hr, rows.property.1]
    exact ⟨⟨f, hc, hk⟩, Subtype.ext (by change runs (mode wr) (List.ofFn f) = rows.val; rw [hf, hr])⟩

theorem count_some (wl wr : Bool) (c : Fin m → ℕ) (k : ℕ) :
    fixedFubiniCount c wl wr (some k) = fixedFubiniRowCount wl wr k c none := by
  classical
  calc
    fixedFubiniCount c wl wr (some k) =
        Nat.card {f : Word c // counted wl wr c f ∧ runNumber wr c f = k} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      simp [fixedFubiniCount, counted, runNumber, and_assoc]
    _ = Nat.card (Path wl wr c k none) := Nat.card_congr (wordPathEquiv wl wr c k)
    _ = _ := path_card wl wr k c none

theorem count_all (wl wr : Bool) (c : Fin m → ℕ) :
    fixedFubiniCount c wl wr none =
      ∑ k ∈ Finset.range ((∑ i, c i) + 1), fixedFubiniRowCount wl wr k c none := by
  classical
  simp_rw [← count_some wl wr c]
  let words : Finset (Word c) := Finset.univ.filter (counted wl wr c)
  have hbound (f : Word c) : runNumber wr c f ∈ Finset.range ((∑ i, c i) + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff, runNumber_eq]
    simpa using run_count_le_length (mode wr) (List.ofFn f)
  have hsome (k : ℕ) : fixedFubiniCount c wl wr (some k) =
      (words.filter (fun f => runNumber wr c f = k)).card := by
    unfold words
    rw [Finset.filter_filter]
    simp [fixedFubiniCount, counted, runNumber, and_assoc]
  have hnone : fixedFubiniCount c wl wr none = words.card := by
    unfold fixedFubiniCount words
    apply congrArg Finset.card
    ext f
    simp [counted]
  rw [hnone]
  simp_rw [hsome]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  congr 1
  ext f
  simp [hbound]

end FixedFubini
