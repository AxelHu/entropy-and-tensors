import WeakEmbeddings.Returns
import AffineEmbeddings.Flat

/-! A compactness principle for events shrinking to an affine flat. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n : ℕ} {K : ℕ → Set (Emb E F)}

variable {S : Flat E F}

structure Closes (K : ℕ → Set (Emb E F)) (S : Flat E F) : Prop where
  closed : ∀ j, IsClosed (K j)
  dec : Antitone K
  lim : ∀ f, (∀ j, f ∈ K j) → f ∈ S

lemma Closes.pull (h : Closes K S) (m : World E F A)
    (u : Bits n) (a : List Bool) (v : List A) :
    Closes (m.returnEvent K u a v) (recur S (word m.φ (List.ofFn u ++ a)) (word m.ψ v)) := by
  constructor
  · intro j
    exact (h.closed j).inter ((h.closed j).preimage (continuous_push _ _))
  · intro i j hij f hf
    exact ⟨h.dec hij hf.1,h.dec hij hf.2⟩
  intro f hf
  exact mem_recur.mpr ⟨h.lim f (fun j => (hf j).1),h.lim _ (fun j => (hf j).2)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
lemma Closes.miss (h : Closes K S) (hem : ¬∃ f ∈ m.admissible, f ∈ S ∧ f ∈ K 0) :
    m.Rare n K := by
  apply of_empty
  by_contra! hn
  let R := fun j => m.admissible ∩ K j
  have hc : ∀ j, IsClosed (R j) := fun j =>
    m.compact_admissible.isClosed.inter (h.closed j)
  have hs : ∀ j, R (j+1) ⊆ R j := fun j _ hf => ⟨hf.1,h.dec (Nat.le_succ j) hf.2⟩
  have hne : ∀ j, (R j).Nonempty := by
    intro j
    obtain ⟨j',hj,f,hf,hh⟩ := hn j
    exact ⟨f,hf,h.dec hj hh⟩
  have h0 : IsCompact (R 0) :=
    m.compact_admissible.of_isClosed_subset (hc 0) Set.inter_subset_left
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed R hs hne h0 hc
  have hm := Set.mem_iInter.mp hf
  exact hem ⟨f,(hm 0).1,h.lim _ (fun j => (hm j).2),(hm 0).2⟩

lemma escape [Fintype A] (u : Bits n) (S₀ : Flat E F)
    (h : ∀ S : Flat E F, S ≤ S₀ → (∃ f ∈ m.admissible, f ∈ S ∧ f ∈ K 0) →
      ∀ a v, ¬∀ f ∈ S, m.through (List.ofFn u ++ a) v f ∈ S)
    (hx : Closes K S₀) : m.Rare n K := by
  suffices haux : ∀ k : ℕ, ∀ S : Flat E F, S ≤ S₀ → Module.finrank ℝ S.direction < k →
      ∀ L, Closes L S → L 0 ⊆ K 0 → m.Rare n L from
    haux _ _ le_rfl (Nat.lt_succ_self _) _ hx le_rfl
  intro k
  induction k with
  | zero => intro S _ hz; exact (Nat.not_lt_zero _ hz).elim
  | succ k ih =>
    intro S hs hr L hl hsub
    by_cases hne : ∃ f ∈ m.admissible, f ∈ S ∧ f ∈ L 0
    · obtain ⟨x,hx,hsx,hx'⟩ := hne
      apply rare_if_lifts u
      intro a v
      have hc := hl.pull m u a v
      let S' := recur S (word m.φ (List.ofFn u ++ a)) (word m.ψ v)
      by_cases he : ∃ f ∈ m.admissible, f ∈ S' ∧ f ∈ m.returnEvent L u a v 0
      · obtain ⟨f,_,hf,_⟩ := he
        have hlt : Module.finrank ℝ S'.direction < Module.finrank ℝ S.direction :=
          recur_lt (h S hs ⟨x,hx,hsx,hsub hx'⟩ a v) ⟨f,hf⟩
        exact ih S' (recur_le.trans hs) (hlt.trans_le (Nat.le_of_lt_succ hr)) _ hc (fun _ hi => hsub hi.1)
      exact hc.miss he
    exact hl.miss hne

end World

end WeakEmbeddings
