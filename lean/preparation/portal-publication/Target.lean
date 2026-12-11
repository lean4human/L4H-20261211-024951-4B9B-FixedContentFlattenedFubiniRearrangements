import Mathlib

def fixedFubiniCompare {m : ℕ} (weak : Bool) (a b : Fin m) : Prop :=
  if weak = true then a ≤ b else a < b

def fixedFubiniRunStart {n m : ℕ} (weakRuns : Bool) (word : Fin n → Fin m)
    (i : Fin n) : Prop :=
  i.val = 0 ∨
    ∃ j : Fin n, j.val + 1 = i.val ∧ ¬ fixedFubiniCompare weakRuns (word j) (word i)

noncomputable def fixedFubiniCount {m : ℕ} (c : Fin m → ℕ)
    (weakLeaders weakRuns : Bool) (runs : Option ℕ) : ℕ := by
  classical
  let n := Finset.sum Finset.univ c
  exact (Finset.univ.filter (fun word : Fin n → Fin m =>
    (∀ a : Fin m, (Finset.univ.filter (fun i : Fin n => word i = a)).card = c a) ∧
    (∀ i j : Fin n, i < j → fixedFubiniRunStart weakRuns word i →
      fixedFubiniRunStart weakRuns word j → fixedFubiniCompare weakLeaders (word i) (word j)) ∧
    (match runs with
    | none => True
    | some k => (Finset.univ.filter (fixedFubiniRunStart weakRuns word)).card = k))).card

def fixedFubiniRowWord {m : ℕ} (r : Fin m → ℕ) : List (Fin m) :=
  (List.finRange m).flatMap (fun i => List.replicate (r i) i)

noncomputable def fixedFubiniRowCount {m : ℕ} (weakLeaders weakRuns : Bool) (k : ℕ) :
    (Fin m → ℕ) → Option (Fin m × Fin m) → ℕ := by
  classical
  exact Nat.rec
    (motive := fun _ => (Fin m → ℕ) → Option (Fin m × Fin m) → ℕ)
    (fun c _ => if ∀ i : Fin m, c i = 0 then 1 else 0)
    (fun _ countTail c previous =>
      Finset.sum (Finset.univ : Finset (∀ i : Fin m, Fin (c i + 1))) (fun row =>
        let r : Fin m → ℕ := fun i => (row i).val
        let letters := fixedFubiniRowWord r
        match letters.head?, letters.getLast? with
        | some a, some b =>
          if (weakRuns = true ∨ ∀ i : Fin m, r i ≤ 1) ∧
              (match previous with
               | none => True
               | some (a₀, b₀) =>
                 fixedFubiniCompare weakLeaders a₀ a ∧ ¬ fixedFubiniCompare weakRuns b₀ a) then
            countTail (fun i => c i - r i) (some (a, b))
          else 0
        | _, _ => 0))
    k

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℕ), 0 < m →
    (∀ i : Fin m, 0 < c i ∧ c i ≤ i.val + 1) →
    ∀ weakLeaders weakRuns : Bool, (weakLeaders = true ∨ weakRuns = true) →
      (∀ k : ℕ, fixedFubiniCount c weakLeaders weakRuns (some k) =
        fixedFubiniRowCount weakLeaders weakRuns k c none) ∧
      fixedFubiniCount c weakLeaders weakRuns none =
        Finset.sum (Finset.range (Finset.sum Finset.univ c + 1))
          (fun k => fixedFubiniRowCount weakLeaders weakRuns k c none)
