import Target
import D5.S3.Combinatorics.FlattenedFubini.RunTransfer

namespace FixedFubini
open D5.S3.Combinatorics.FlattenedFubini.RunTransfer

variable {m : ℕ}

def mode : Bool → OrderMode
  | true => .weak
  | false => .strict

theorem mode_rel (b : Bool) (x y : Fin m) :
    (mode b).rel x y ↔ fixedFubiniCompare b x y := by
  cases b <;> simp [mode, OrderMode.rel, fixedFubiniCompare]

theorem finRange_pairwise_lt (m : ℕ) : (List.finRange m).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

theorem row_count (r : Fin m → ℕ) (i : Fin m) :
    (fixedFubiniRowWord r).count i = r i := by
  classical
  rw [fixedFubiniRowWord, List.count_flatMap]
  rw [List.finRange, List.map_ofFn, List.sum_ofFn]
  simp [List.count_replicate, beq_iff_eq]

theorem row_sorted (r : Fin m → ℕ) : (fixedFubiniRowWord r).Pairwise (· ≤ ·) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun i _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  exact (finRange_pairwise_lt m).imp (by
    intro i j hij x hx y hy
    rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
    exact le_of_lt hij)

theorem row_chain (b : Bool) (r : Fin m → ℕ) :
    (fixedFubiniRowWord r).IsChain ((mode b).rel) ↔
      b = true ∨ ∀ i, r i ≤ 1 := by
  cases b
  · simp only [mode, OrderMode.rel, Bool.false_eq_true, false_or,
      List.isChain_iff_pairwise]
    rw [← show (fixedFubiniRowWord r).Nodup ↔ ∀ i, r i ≤ 1 by
      simp [List.nodup_iff_count_le_one, row_count]]
    constructor
    · exact fun h => h.imp fun hab => ne_of_lt hab
    · intro h
      change List.Pairwise (· ≠ ·) _ at h
      rw [List.pairwise_iff_getElem] at h ⊢
      have hs := List.pairwise_iff_getElem.mp (row_sorted r)
      exact fun i j hi hj hij => lt_of_le_of_ne (hs i j hi hj hij) (h i j hi hj hij)
  · simp [mode, OrderMode.rel, (row_sorted r).isChain]

theorem row_eq_of_chain (b : Bool) {w : List (Fin m)} (h : w.IsChain ((mode b).rel)) :
    w = fixedFubiniRowWord (fun i => w.count i) := by
  have hw : w.Pairwise (· ≤ ·) := by
    cases b
    · exact (h.imp fun _ _ hab => le_of_lt hab).pairwise
    · change w.IsChain (· ≤ ·) at h
      exact h.pairwise
  have hp : w.Perm (fixedFubiniRowWord (fun i => w.count i)) :=
    List.perm_iff_count.mpr (fun i => (row_count (fun j => w.count j) i).symm)
  exact hp.eq_of_pairwise' hw (row_sorted _)

end FixedFubini
