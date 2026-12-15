import LerayColours.Grid
import LerayColours.Channel

/-! The row tests and the clean part they detect. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]
  {K : Family V} {T X S : Finset V} {i j : V} {r u : Finset (Grid V)}

def clears (K : Family V) (T : Finset V) : Family V := {s | ∀ i ∈ T, s.erase i ∈ K}
def marked (K : Family V) (T X : Finset V) : Family V := (Kᶜ ∩ box X) ∩ clears K T

def allRows (K : Family V) (T X : Finset V) : Family (Grid V) :=
  tests T (fun i => (row T i).copy Kᶜ) ∩ box ((panel T).lift X)

def clean (K : Family V) (T : Finset V) : Family (Grid V) :=
  {r | high T r ∈ clears K T}

def core (K : Family V) (T X : Finset V) := allRows K T X ∩ clean K T
def diagonal (K : Family V) (T X : Finset V) : Family (Grid V) :=
  {r | r ∈ allRows K T X ∧ marks T ⊆ r}

lemma Lower.clears (h : Lower K) (T : Finset V) : Lower (clears K T) := by
  intro s t e h' i hi
  exact h (erase_subset_erase i e) (h' i hi)

lemma Lower.clean (h : Lower K) (T : Finset V) : Lower (clean K T) :=
  fun _ _ e h' => h.clears T (high_mono T e) h'

lemma Lower.rows (h : Lower K) (T X : Finset V) :
    Middle (allRows K T X) := by
  apply Upper.slice
  intro s t hst hs i hi
  exact (row T i).upper h.dual hst (hs i hi)

lemma Lower.diag (h : Lower K) (T X : Finset V) : Middle (diagonal K T X) :=
  fun _ _ _ e e' hs ht => ⟨h.rows T X e e' hs.1 ht.1,hs.2.trans e⟩

lemma Lower.first (h : Lower K) (T X : Finset V) :
    Initial (core K T X) (allRows K T X) :=
  ⟨fun _ e => e.1,fun _ _ h' hs ht => ⟨hs,h.clean T h' ht.2⟩⟩

lemma active (h : S ∈ marked K T X) : T ⊆ S := by
  intro i hi
  by_contra hn
  exact h.1.1 (by simpa [erase_eq_of_notMem hn] using h.2 i hi)

lemma allRows_bound [Fintype V] {d : ℕ} (h : Lower K) (hr : Regular k Kᶜ d)
    (T X : Finset V) : Bound k (allRows K T X) (#T * d) :=
  (test_bound T (fun i => (row T i).copy Kᶜ) (fun i _ =>
    ⟨(row T i).upper h.dual,(row T i).regular rfl h.dual hr⟩)).2 _

end LerayColours
