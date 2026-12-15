import SimilarityDimension.Contract

/-! First successes within a residue class are disjoint, and pay from a single cover regardless of the time horizon. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M b ℓ : ℕ}

variable (H : ℕ → Check A n b) (clock a : ℕ → ℝ) {B : List A → Prop}

lemma alarms_insert (j : ℕ) (S : Finset ℕ) :
    D.alarms H clock (insert j S) =
      fun z => D.alarms H clock S z ∨ D.alarm (H j) (clock j) z := by
  funext z
  simp [alarms,or_comm]

theorem window_account (hb : D.freq M B ≤ 1/4) (S : Finset ℕ)
    (hc : ∀ j ∈ S, 0 ≤ a j ∧ D.space M n b (clock j) ∧ D.Contract M (clock j) (a j) B (H j))
    (hg : ∀ i ∈ S, ∀ j ∈ S, i < j → clock i+D.gap n b ≤ clock j) :
    (∑ j ∈ S, a j)/2 ≤ D.freq M (D.alarms H clock S) ∧
      D.freq M (D.alarms H clock S) ≤ 2 * D.freq M (fun z => B z ∧ D.alarms H clock S z) := by
  induction S using Finset.induction_on_max with
  | empty =>
    have he (z : List A) : ¬D.alarms H clock ∅ z := by simp [alarms]
    rw [D.freq_empty M _ he,D.freq_empty M _ (fun z h => he z h.2)]
    simp
  | insert j S hj ih =>
    obtain ⟨ha,hs,ht⟩ := hc j (mem_insert_self _ _)
    have he : S ⊆ insert j S := subset_insert _ _
    obtain ⟨hl,hu⟩ := ih (fun i hi => hc _ (he hi))
      (fun i hi k hk => hg i (he hi) k (he hk))
    have hp := D.alarms_local H clock S (fun i hi => ⟨(hc i (he hi)).2.1.1,
      hg _ (he hi) _ (mem_insert_self _ _) (hj _ hi)⟩)
    have hh := D.contract_lo hs ht hp
    have hi := D.contract_hi hs ht hp
    have hx := D.freq_le (P:=fun z => B z ∧ D.alarms H clock S z) (Q:=B)
      M (fun _ h => h.1)
    have hz : a j/2 ≤ a j * (1-D.freq M (D.alarms H clock S)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by linarith) ha
    have hn : j ∉ S := fun h => (hj j h).false
    rw [alarms_insert,sum_insert hn,freq_diff,freq_union]
    constructor <;> linarith

theorem window_all (hb : D.freq M B ≤ 1/4) (S : Finset ℕ)
    (hc : ∀ j ∈ S, 0 ≤ a j ∧ D.space M n b (clock j) ∧ D.Contract M (clock j) (a j) B (H j))
    {k : ℕ} (hk : 0 < k)
    (hg : ∀ i j : ℕ, i+k ≤ j → clock i+D.gap n b ≤ clock j) :
    ∑ j ∈ S, a j ≤ k * (4 * D.freq M B) := by
  have hh (r : ℕ) : ∑ j ∈ S with j%k = r, a j ≤ 4*D.freq M B := by
    let T := S.filter (fun j => j%k = r)
    have he := D.window_account H clock a hb T (fun j hj => hc j (mem_filter.mp hj).1)
      (fun i hi j hj e => hg i j (by
        have hm : j ≡ i [MOD k] := (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
        exact le_of_not_gt (fun h => e.not_ge (hm.le_of_lt_add h))))
    have hf := D.freq_le (P:=fun z => B z ∧ D.alarms H clock T z) (Q:=B) M (fun _ h => h.1)
    change ∑ j ∈ T, a j ≤ _
    linarith
  rw [←sum_fiberwise_of_maps_to (t:=range k) (g:=fun j => j%k)
    (fun i _ => mem_range.mpr (Nat.mod_lt i hk)) a]
  simpa using sum_le_sum (s:=range k) (fun i _ => hh i)

end SIFS

end SimilarityDimension
