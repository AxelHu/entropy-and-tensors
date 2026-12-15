import DiagonalOverlap.Mean

/-! After revealing all linear parts, a grid per block and the discarded blocks. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {J : Type*} {A L B : J → Type*} [∀ j, Fintype (A j)]
    (lin : ∀ j, A j → L j) (grid : (∀ j, L j) → ∀ j, A j → B j)
    (keep : (∀ j, L j) → (∀ j, B j) → Finset J)

def readL (x : ∀ j, A j) := fun j => lin j (x j)

def readB (x : ∀ j, A j) := fun j => grid (readL lin x) j (x j)

def kept (x : ∀ j, A j) := keep (readL lin x) (readB lin grid x)

/-- The all-linear-part report fixes the grids. The cell report fixes
the retained set. Only discarded coordinates are then revealed exactly. -/
def reveal (x : ∀ j, A j) :=
  (readL lin x, readB lin grid x,
    fun j => if j ∈ kept lin grid keep x then none else some (x j))

def localSet (x : ∀ j, A j) (j : J) : Finset (A j) :=
  univ.filter fun y => lin j y = lin j (x j) ∧
    grid (readL lin x) j y = grid (readL lin x) j (x j) ∧
    (j ∉ kept lin grid keep x → y = x j)

theorem reveal_iff (x y : ∀ j, A j) :
    reveal lin grid keep y = reveal lin grid keep x ↔
    ∀ j, y j ∈ localSet lin grid keep x j := by
  simp only [reveal, Prod.mk.injEq, localSet, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hl,hb,hc⟩ j
    have hk : kept lin grid keep y = kept lin grid keep x := by rw [kept, kept, hl, hb]
    refine ⟨congrFun hl j, ?_, ?_⟩
    · have h := congrFun hb j
      simp only [readB, hl] at h
      exact h
    · intro hn
      have h := congrFun hc j
      simpa only [hk, if_neg hn, Option.some.injEq] using h
  · intro h
    have hl : readL lin y = readL lin x := funext fun j => (h j).1
    have hb : readB lin grid y = readB lin grid x := by
      ext j
      simp only [readB, hl]
      exact (h j).2.1
    have hk : kept lin grid keep y = kept lin grid keep x := by rw [kept, kept, hl, hb]
    refine ⟨hl,hb,?_⟩
    funext j
    by_cases hj : j ∈ kept lin grid keep x
    · simp [hk, hj]
    · simp [hk, hj, (h j).2.2 hj]

end DiagonalOverlap
