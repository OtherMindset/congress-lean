/-
Symmetry reduction for pair conditions (kissing configurations).

If finitely many maps `gen k` each send a finite set `S` into itself and are injective, a relation
`ok` is invariant under each of them, every element of `S` is reached from a representative by a word
in the maps, and every representative is `ok` with every element of `S`, then all pairs of `S` are
`ok`. The maps are bijections of `S` (injective self-maps of a finite set), so the inverse of each
step stays inside `S`; that is where finiteness is used.
-/
import Mathlib.Data.Finset.Card

namespace SymReduce

/-- A word `w` applied to `x`: the last letter acts first. -/
def applyW {α : Type*} (gen : ℕ → α → α) (w : List ℕ) (x : α) : α := w.foldr gen x

theorem sym_reduce {α : Type*} [DecidableEq α] (S : Finset α) (ok : α → α → Prop)
    (gen : ℕ → α → α) (reps : List α)
    (hmaps : ∀ k, ∀ x ∈ S, gen k x ∈ S)
    (hinj : ∀ k, Function.Injective (gen k))
    (hinv : ∀ k x y, ok (gen k x) (gen k y) ↔ ok x y)
    (hrepS : ∀ r ∈ reps, r ∈ S)
    (hreach : ∀ x ∈ S, ∃ r ∈ reps, ∃ w : List ℕ, x = applyW gen w r)
    (hrep : ∀ r ∈ reps, ∀ y ∈ S, ok r y) :
    ∀ x ∈ S, ∀ y ∈ S, ok x y := by
  -- every step is onto `S`
  have hsurj : ∀ k, ∀ y ∈ S, ∃ y' ∈ S, gen k y' = y := by
    intro k y hy
    obtain ⟨a, ha, h⟩ := Finset.surj_on_of_inj_on_of_card_le (fun a _ => gen k a)
      (fun a ha => hmaps k a ha) (fun a b _ _ h => hinj k h) le_rfl y hy
    exact ⟨a, ha, h.symm⟩
  have key : ∀ w : List ℕ, ∀ r ∈ reps, applyW gen w r ∈ S ∧ ∀ y ∈ S, ok (applyW gen w r) y := by
    intro w
    induction w with
    | nil => intro r hr; exact ⟨hrepS r hr, hrep r hr⟩
    | cons k w ih =>
      intro r hr
      obtain ⟨hS, hok⟩ := ih r hr
      refine ⟨hmaps k _ hS, ?_⟩
      intro y hy
      obtain ⟨y', hy', rfl⟩ := hsurj k y hy
      exact (hinv k _ _).mpr (hok y' hy')
  intro x hx y hy
  obtain ⟨r, hr, w, rfl⟩ := hreach x hx
  exact (key w r hr).2 y hy

end SymReduce

#print axioms SymReduce.sym_reduce
