import Rows

namespace FixedFubini
open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {m : ℕ}

abbrev Row (m : ℕ) := List (Fin m)

def endpoints (row : Row m) : Option (Fin m × Fin m) :=
  row.head?.bind fun a => row.getLast?.map fun b => (a, b)

def permitted (leadersWeak runsWeak : Bool) (p : Option (Fin m × Fin m)) (row : Row m) : Prop :=
  row ≠ [] ∧ row.IsChain ((mode runsWeak).rel) ∧
    match p with
    | none => True
    | some (a, b) => ∃ x, row.head? = some x ∧
        fixedFubiniCompare leadersWeak a x ∧ ¬ fixedFubiniCompare runsWeak b x

def fits (leadersWeak runsWeak : Bool) :
    Option (Fin m × Fin m) → List (Row m) → Prop
  | _, [] => True
  | p, row :: rest => permitted leadersWeak runsWeak p row ∧
      fits leadersWeak runsWeak (endpoints row) rest

def Path (leadersWeak runsWeak : Bool) (c : Fin m → ℕ) (k : ℕ)
    (p : Option (Fin m × Fin m)) :=
  {rows : List (Row m) // rows.length = k ∧
    (∀ i, rows.flatten.count i = c i) ∧ fits leadersWeak runsWeak p rows}

theorem endpoints_some {row : Row m} (h : row ≠ []) :
    endpoints row = some (row.head h, row.getLast h) := by
  simp [endpoints, List.head?_eq_some_head h, List.getLast?_eq_some_getLast h]

theorem fits_nonempty {wl wr : Bool} {p : Option (Fin m × Fin m)} {rows : List (Row m)}
    (h : fits wl wr p rows) : [] ∉ rows := by
  induction rows generalizing p with
  | nil => simp
  | cons row rest ih =>
    rw [fits] at h
    exact fun hn => (List.mem_cons.mp hn).elim (fun he => h.1.1 he.symm) (ih h.2)

theorem fits_sorted {wl wr : Bool} {p : Option (Fin m × Fin m)} {rows : List (Row m)}
    (h : fits wl wr p rows) : ∀ row ∈ rows, row.IsChain ((mode wr).rel) := by
  induction rows generalizing p with
  | nil => simp
  | cons row rest ih =>
    rw [fits] at h
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1.2.1
    · exact ih h.2 r hr

theorem fits_cut {wl wr : Bool} {p : Option (Fin m × Fin m)} {rows : List (Row m)}
    (h : fits wl wr p rows) :
    rows.IsChain (fun u v => ∃ hu hv, ¬ (mode wr).rel (u.getLast hu) (v.head hv)) := by
  induction rows generalizing p with
  | nil => simp
  | cons u rows ih =>
    cases rows with
    | nil => simp
    | cons v rest =>
      rw [fits] at h
      have hv := h.2.1.1
      have hpair := h.2.1.2.2
      rw [endpoints_some h.1.1] at hpair
      obtain ⟨x, hx, _, hc⟩ := hpair
      have he : v.head hv = x := by simpa [List.head?_eq_some_head hv] using hx
      exact List.isChain_cons_cons.mpr
        ⟨⟨h.1.1, hv, fun hh => hc ((mode_rel _ _ _).mp (he ▸ hh))⟩, ih h.2⟩

theorem fits_runs {wl wr : Bool} {p : Option (Fin m × Fin m)} {rows : List (Row m)}
    (h : fits wl wr p rows) : runs (mode wr) rows.flatten = rows :=
  (maximal_runs_iff _ _ _).mpr ⟨rfl, fits_nonempty h, fits_sorted h, fits_cut h⟩

instance path_finite (wl wr : Bool) (c : Fin m → ℕ) (k : ℕ) (p : Option (Fin m × Fin m)) :
    Finite (Path wl wr c k p) := by
  let f (rows : Path wl wr c k p) (i : Fin (∑ x, c x)) : Fin m :=
    rows.val.flatten[i.val]'(by
      have hlen : rows.val.flatten.length = ∑ x, c x := by
        rw [length_eq_sum_count]
        exact Finset.sum_congr rfl (fun x _ => rows.property.2.1 x)
      rw [hlen]
      exact i.isLt)
  apply Finite.of_injective f
  intro u v huv
  have hlu : u.val.flatten.length = ∑ x, c x := by
    rw [length_eq_sum_count]
    exact Finset.sum_congr rfl (fun x _ => u.property.2.1 x)
  have hlv : v.val.flatten.length = ∑ x, c x := by
    rw [length_eq_sum_count]
    exact Finset.sum_congr rfl (fun x _ => v.property.2.1 x)
  have hf : u.val.flatten = v.val.flatten := by
    apply List.ext_getElem (hlu.trans hlv.symm)
    intro i hi hj
    exact congrFun huv ⟨i, hlu ▸ hi⟩
  apply Subtype.ext
  rw [← fits_runs u.property.2.2, ← fits_runs v.property.2.2, hf]

end FixedFubini
