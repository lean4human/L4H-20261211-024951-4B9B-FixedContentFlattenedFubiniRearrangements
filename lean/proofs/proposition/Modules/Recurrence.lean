import Paths

namespace FixedFubini

variable {m : ℕ}

abbrev Choice (c : Fin m → ℕ) := (i : Fin m) → Fin (c i + 1)

def rowOfChoice {c : Fin m → ℕ} (r : Choice c) : Row m :=
  fixedFubiniRowWord (fun i => (r i).val)

abbrev Branch (wl wr : Bool) {c : Fin m → ℕ} (k : ℕ) (p : Option (Fin m × Fin m))
    (r : Choice c) :=
  {_tail : Path wl wr (fun i => c i - (r i).val) k (endpoints (rowOfChoice r)) //
    permitted wl wr p (rowOfChoice r)}

noncomputable def path_succ_equiv (wl wr : Bool) (c : Fin m → ℕ) (k : ℕ)
    (p : Option (Fin m × Fin m)) :
    Path wl wr c (k + 1) p ≃ (r : Choice c) × Branch wl wr k p r := by
  let join : ((r : Choice c) × Branch wl wr k p r) → Path wl wr c (k + 1) p := fun x =>
    ⟨rowOfChoice x.1 :: x.2.val.val, by
      refine ⟨by simp [x.2.val.property.1], ?_, x.2.property, x.2.val.property.2.2⟩
      intro i
      simp only [List.flatten_cons, List.count_append, rowOfChoice, row_count, x.2.val.property.2.1]
      exact Nat.add_sub_of_le (Nat.le_of_lt_succ (x.1 i).isLt)⟩
  apply Equiv.symm
  apply Equiv.ofBijective join
  constructor
  · rintro ⟨r, x⟩ ⟨s, y⟩ h
    have hrows := congrArg Subtype.val h
    change rowOfChoice r :: x.val.val = rowOfChoice s :: y.val.val at hrows
    obtain ⟨hr, ht⟩ := List.cons.inj hrows
    have hrs : r = s := by
      funext i
      apply Fin.ext
      simpa [rowOfChoice, row_count] using congrArg (List.count i) hr
    subst s
    congr
    exact Subtype.ext (Subtype.ext ht)
  · rintro ⟨rows, hlen, hc, hf⟩
    cases rows with
    | nil => simp at hlen
    | cons row tail =>
      rw [fits] at hf
      simp only [List.flatten_cons, List.count_append] at hc
      let r : Choice c := fun i => ⟨row.count i, by have := hc i; omega⟩
      have hr : rowOfChoice r = row := (row_eq_of_chain wr hf.1.2.1).symm
      have htail : ∀ i, tail.flatten.count i = c i - (r i).val := by
        intro i
        have := hc i
        change _ = _ - row.count i
        omega
      let x : Branch wl wr k p r := ⟨⟨tail, by simpa using hlen, htail,
        by simpa only [hr] using hf.2⟩, by simpa only [hr] using hf.1⟩
      exact ⟨⟨r, x⟩, Subtype.ext (by exact List.cons.injEq .. |>.mpr ⟨hr, rfl⟩)⟩

open Classical in
private theorem branch_card (wl wr : Bool) {c : Fin m → ℕ} (k : ℕ)
    (p : Option (Fin m × Fin m)) (r : Choice c) :
    Nat.card (Branch wl wr k p r) =
      match (rowOfChoice r).head?, (rowOfChoice r).getLast? with
      | some a, some b =>
        if (wr = true ∨ ∀ i, (r i).val ≤ 1) ∧
            (match p with
             | none => True
             | some (a₀, b₀) => fixedFubiniCompare wl a₀ a ∧ ¬ fixedFubiniCompare wr b₀ a)
        then Nat.card (Path wl wr (fun i => c i - (r i).val) k (some (a, b)))
        else 0
      | _, _ => 0 := by
  classical
  by_cases h : rowOfChoice r = []
  · simp only [h, List.head?_nil, List.getLast?_nil]
    let : IsEmpty (Branch wl wr k p r) := ⟨fun x => x.property.1 h⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  · have hhead := List.head?_eq_some_head h
    have hlast := List.getLast?_eq_some_getLast h
    rw [hhead, hlast]
    have hequiv : permitted wl wr p (rowOfChoice r) ↔
        (wr = true ∨ ∀ i, (r i).val ≤ 1) ∧
          (match p with
           | none => True
           | some (a₀, b₀) =>
             fixedFubiniCompare wl a₀ ((rowOfChoice r).head h) ∧
               ¬ fixedFubiniCompare wr b₀ ((rowOfChoice r).head h)) := by
      unfold permitted
      rw [and_iff_right h, show (rowOfChoice r).IsChain ((mode wr).rel) ↔ _ from row_chain wr _]
      cases p <;> simp [hhead]
    have hc (hp : permitted wl wr p (rowOfChoice r)) :
        Nat.card (Branch wl wr k p r) =
          Nat.card (Path wl wr (fun i => c i - (r i).val) k (endpoints (rowOfChoice r))) :=
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => hp)
    by_cases hp : permitted wl wr p (rowOfChoice r)
    · rw [hc hp, endpoints_some h]
      exact (ite_eq_left (hequiv.mp hp)).symm
    · let : IsEmpty (Branch wl wr k p r) := ⟨fun x => hp x.property⟩
      simp only [ite_eq_right (mt hequiv.mpr hp)]
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem path_card (wl wr : Bool) (k : ℕ) (c : Fin m → ℕ)
    (p : Option (Fin m × Fin m)) :
    Nat.card (Path wl wr c k p) = fixedFubiniRowCount wl wr k c p := by
  classical
  induction k generalizing c p with
  | zero =>
    change Nat.card (Path wl wr c 0 p) = if ∀ i, c i = 0 then 1 else 0
    by_cases hc : ∀ i, c i = 0
    · rw [ite_eq_left hc, Nat.card_eq_one_iff_exists]
      refine ⟨⟨[], rfl, fun i => (hc i).symm, trivial⟩, fun y => Subtype.ext ?_⟩
      exact List.length_eq_zero_iff.mp y.property.1
    · rw [ite_eq_right hc]
      let : IsEmpty (Path wl wr c 0 p) := ⟨fun x => hc (by
        have he := List.length_eq_zero_iff.mp x.property.1
        intro i
        simpa [he] using (x.property.2.1 i).symm)⟩
      exact Nat.card_eq_zero.mpr (Or.inl inferInstance)
  | succ k ih =>
    rw [Nat.card_congr (path_succ_equiv wl wr c k p), Nat.card_sigma]
    unfold fixedFubiniRowCount
    apply Finset.sum_congr rfl
    intro r _
    rw [branch_card]
    change _ = match (rowOfChoice r).head?, (rowOfChoice r).getLast? with
      | some a, some b =>
        if (wr = true ∨ ∀ i, (r i).val ≤ 1) ∧
            (match p with
             | none => True
             | some (a₀, b₀) => fixedFubiniCompare wl a₀ a ∧ ¬ fixedFubiniCompare wr b₀ a)
        then fixedFubiniRowCount wl wr k (fun i => c i - (r i).val) (some (a, b))
        else 0
      | _, _ => 0
    split <;> simp only [ih]

end FixedFubini
