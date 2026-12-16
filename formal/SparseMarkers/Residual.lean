import SparseMarkers.Companion

/-! Only the primary branch can hit the small interval, and it does so at every stage. -/
open Finset
namespace SparseMarkers
set_option maxHeartbeats 1200000

noncomputable section

def Localized (j : ℕ) (z : E) : Prop := Near j z ∧ z ∈ U (k j) '' K
def Primary (j : ℕ) : Prop :=
  ∀ z ∈ K, (Near j (U (k j) z) ∨ Far j (U (k j) z)) ∧ Reserve (k j) (U (k j) z)

structure Valid (j : ℕ) : Prop where
  ledger : Ledger j
  hit : ∃ z ∈ K, Near j z
  cover : ∀ z ∈ K, Localized j z ∨ Far j z

lemma solve (j : ℕ) (his : Ledger j) (hp : Primary j) {z : E} (hz : z ∈ K) :
    Localized j z ∨ Far j z := by
  rcases classify hz with e|e
  · exact .inr (zero_far e.le)
  cases e with
  | neg l _ he => exact .inr (zero_far (by linarith [pw (3*l)]))
  | pos l m small he =>
    exact .inr (by
      rcases mark_zones m j with h|h
      · exact ordinary_far h he
      · exact later_far h small)
  | special l m u hu e =>
    subst z
    rcases mark_zones m j with h|h
    · by_cases prior : l < k j
      · exact .inr (prior_far prior (his l m h u hu))
      rcases mark_same m (not_lt.mp prior) h with hl|⟨hj,hl⟩
      · subst l
        rcases (hp u hu).1 with t|t
        · exact .inl ⟨t,u,hu,rfl⟩
        · exact .inr t
      · subst l
        cases j with
        | zero => exact False.elim (hj rfl)
        | succ j => exact .inr (helper_far j hu)
    · exact .inr (later_far h (show |Q (U l u)| ≤ 2*r^(3*l) from PQ l (K_apply mG hu)))

lemma start : Valid 0 := by
  have hd : Ledger 0 := by
    intro l hl hv z hz
    have h1 := mark_same hl (j:=0) (mark_min hl) hv
    rcases h1 with rfl|⟨h1,_⟩
    · exact (primary_zero hz).2
    · contradiction
  have ht := K_P 3 K_start
  have he : |Q (P 3 0)| ≤ 2*r^9 := PQ 3 K_start
  exact ⟨hd,⟨_,K_U (k 0) ht,first_near ht he⟩,fun _ hz =>
    solve 0 hd (fun _ hy => primary_zero hy) hz⟩

lemma localized_x {j : ℕ} {z : E} (h : Localized j z) : |z.1-ξ 0| ≤ r^(k j) := by
  obtain ⟨_,y,hy,rfl⟩ := h
  exact Px _ (K_apply mG hy)

lemma localized_of_near {j : ℕ} (hv : Valid j) {z : E} (hz : z ∈ K) (hn : Near j z) :
    Localized j z := by
  rcases hv.cover z hz with e|e
  · exact e
  · unfold Far at e
    unfold Near at hn
    linarith [au j]

lemma next_primary {j : ℕ} (hv : Valid j) : Primary (j+1) := by
  intro z hz
  rcases hv.cover z hz with e|e
  · have h := next_near e.1 (localized_x e)
    exact ⟨.inl h,near_res h⟩
  · have h := next_far hz e
    exact ⟨.inr h.1,h.2⟩

lemma advance {j : ℕ} (hv : Valid j) : Valid (j+1) := by
  have hp := next_primary hv
  have hd : Ledger (j+1) := by
    intro l hl hh z hz
    rcases mark_zones hl j with h|h
    · exact hv.ledger l hl h z hz
    rcases mark_same hl h hh with rfl|⟨_,hl'⟩
    · exact (hp z hz).2
    · subst l;exact helper_res hv.ledger hz
  obtain ⟨z,hz,hn⟩ := hv.hit
  have hx := localized_x (localized_of_near hv hz hn)
  exact ⟨hd,⟨_,K_U (k (j+1)) hz,next_near hn hx⟩,fun _ h => solve _ hd hp h⟩

lemma valid (j : ℕ) : Valid j := by
  induction j with
  | zero => exact start
  | succ j ih => exact advance ih

theorem isolated (j : ℕ) :
    (∃ z ∈ K, Near j z) ∧ ∀ z ∈ K, Near j z ∨ Far j z := by
  have hv := valid j
  exact ⟨hv.hit,fun z hz => (hv.cover z hz).imp (·.1) id⟩
end

end SparseMarkers
