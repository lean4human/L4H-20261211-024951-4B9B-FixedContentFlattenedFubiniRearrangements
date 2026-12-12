import Paths

namespace FixedFubini
open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {m : ℕ}

def enters (wl wr : Bool) (p : Option (Fin m × Fin m)) (rows : List (Row m)) : Prop :=
  match p, rows.head? with
  | some (a, b), some row => ∃ x, row.head? = some x ∧
      fixedFubiniCompare wl a x ∧ ¬ fixedFubiniCompare wr b x
  | _, _ => True

theorem fits_heads {wl wr : Bool} {rows : List (Row m)} {p : Option (Fin m × Fin m)}
    (h : fits wl wr p rows) :
    (rows.filterMap List.head?).IsChain ((mode wl).rel) := by
  induction rows generalizing p with
  | nil => simp
  | cons row rows ih =>
    rw [fits] at h
    rw [List.filterMap_cons, List.head?_eq_some_head h.1.1]
    cases rows with
    | nil => simp
    | cons next rest =>
      have hnext := h.2.1.1
      have hp := h.2.1.2.2
      rw [endpoints_some h.1.1] at hp
      obtain ⟨x, hx, hl, _⟩ := hp
      have hx' : next.head hnext = x := by simpa [List.head?_eq_some_head hnext] using hx
      simp only [List.filterMap_cons, List.head?_eq_some_head hnext]
      exact List.isChain_cons_cons.mpr ⟨(mode_rel _ _ _).mpr (hx' ▸ hl), by
        simpa only [List.filterMap_cons, List.head?_eq_some_head hnext] using ih h.2⟩

theorem fits_of_geometry {wl wr : Bool} {rows : List (Row m)} {p : Option (Fin m × Fin m)}
    (hn : [] ∉ rows) (hs : ∀ row ∈ rows, row.IsChain ((mode wr).rel))
    (hc : rows.IsChain (fun u v => ∃ hu hv, ¬ (mode wr).rel (u.getLast hu) (v.head hv)))
    (hl : (rows.filterMap List.head?).IsChain ((mode wl).rel))
    (hp : enters wl wr p rows) : fits wl wr p rows := by
  induction rows generalizing p with
  | nil => trivial
  | cons row rows ih =>
    have hr : row ≠ [] := fun he => hn (he ▸ List.mem_cons_self)
    have hn' : [] ∉ rows := fun h => hn (List.mem_cons_of_mem _ h)
    have hs' : ∀ row ∈ rows, row.IsChain ((mode wr).rel) :=
      fun u hu => hs u (List.mem_cons_of_mem _ hu)
    have hPerm : permitted wl wr p row := by
      refine ⟨hr, hs row List.mem_cons_self, ?_⟩
      cases p with
      | none => trivial
      | some ab => rcases ab with ⟨a, b⟩; exact hp
    refine ⟨hPerm, ih hn' hs' hc.tail ?_ ?_⟩
    · rw [List.filterMap_cons, List.head?_eq_some_head hr] at hl
      exact hl.tail
    · cases rows with
      | nil => simp [enters, endpoints_some hr]
      | cons v rest =>
        obtain ⟨hu, hv, hcut⟩ := (List.isChain_cons_cons.mp hc).1
        have hsides : (mode wl).rel (row.head hu) (v.head hv) := by
          simp only [List.filterMap_cons, List.head?_eq_some_head hu,
            List.head?_eq_some_head hv] at hl
          exact (List.isChain_cons_cons.mp hl).1
        rw [endpoints_some hu]
        exact ⟨v.head hv, List.head?_eq_some_head hv,
          (mode_rel _ _ _).mp hsides, fun he => hcut ((mode_rel _ _ _).mpr he)⟩

theorem fits_of_word {wl wr : Bool} {w : List (Fin m)}
    (h : Flattened (mode wr) (mode wl) w) :
    fits wl wr none (runs (mode wr) w) := by
  obtain ⟨_, hn, hs, hc⟩ := (maximal_runs_iff (mode wr) w _).mp rfl
  exact fits_of_geometry hn hs hc h (by cases runs (mode wr) w <;> trivial)

theorem fits_flattened {wl wr : Bool} {p : Option (Fin m × Fin m)}
    {rows : List (Row m)} (h : fits wl wr p rows) :
    Flattened (mode wr) (mode wl) rows.flatten := by
  unfold Flattened
  rw [fits_runs h]
  exact fits_heads h

end FixedFubini
