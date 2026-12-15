import AffineEmbeddings.Rare

/-! Fresh prefixes turn visits into bounded returns, with an additive endpoint cost. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable {m : Model E F A} {T n N L : ℕ} {s : m.State}

lemma today (s : m.State) (ω : Bits T) (i j : ℕ) :
    atDay s ω (i+j) = (atDay s ω i).step (frag ω i j) := by
  simp only [atDay,frag_cat,State.step_cat,Nat.zero_add]

lemma atDay_interval (s : m.State) (ω : Bits T) {i j : ℕ} (h : i ≤ j) :
    atDay s ω j = (atDay s ω i).step (frag ω i (j-i)) := by
  simpa only [Nat.add_sub_of_le h] using today s ω i (j-i)

def marked (K : Set (Emb E F)) (s : m.State) (u : Bits n) (ω : Bits T) (j : ℕ) :=
  (atDay s ω (2*n*j)).emb ∈ K ∧ block ω (2*n*j) n = u

lemma valid_mark {j : ℕ} (h : j < N) (ht : 2*n*N ≤ T) :
    2*n*j+n ≤ T := by
  have hx := (Nat.mul_le_mul_left (2*n) h).trans ht
  rw [Nat.mul_succ] at hx
  omega

lemma mark_visits (K : Set (Emb E F)) (s : m.State) (u : Bits n) (ht : 2*n*N ≤ T) :
    visits n K s T N / (2:ℝ)^n =
      av (univ : Finset (Bits T)) (fun ω => ∑ j ∈ range N, pulse (marked K s u ω j)) := by
  unfold visits
  rw [av_sum,av_sum,sum_divide]
  refine sum_congr rfl ?_
  intro j hj
  apply pulse_resample (valid_mark (mem_range.mp hj) ht) u
  intro ω v
  simp only [atDay,frag_away ω v (Or.inl (Nat.zero_add _).le)]

lemma pay_returns (K H : Set (Emb E F)) (s : m.State) (u : Bits n)
    (ht : 2*n*N ≤ T) (hl : 0 < L)
    (h : ∀ (ω : Bits T) j, again N L (marked K s u ω) j →
      (atDay s ω (2*n*j)).emb ∈ H) :
    visits n K s T N / (2:ℝ)^n ≤ N/(L:ℝ)+1 + visits n H s T N := by
  rw [mark_visits K s u ht,visits]
  have h' : av (univ : Finset (Bits T)) (fun _ => (N:ℝ)/L+1) = (N:ℝ)/L+1 :=
    av_const univ_nonempty _
  rw [← h',← av_add]
  apply av_le
  intro ω _
  exact (again_bound N L hl (marked K s u ω)).trans
    (add_le_add le_rfl (sum_le_sum fun j _ => pulse_mono (h ω j)))

lemma rare_if_returns {K : ℕ → Set (Emb E F)} (u : Bits n)
    (h : ∀ L : ℕ, ∃ H : ℕ → Set (Emb E F), m.Rare n H ∧
      ∀ j (s : m.State) T N, 2*n*N ≤ T → ∀ (ω : Bits T) k,
        again N L (marked (K j) s u ω) k → (atDay s ω (2*n*k)).emb ∈ H j) :
    m.Rare n K := by
  intro η hη
  let δ := η / (2 * (2:ℝ)^n)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt (1/δ)
  have ht : 0 < (L:ℝ) := lt_trans (by positivity) hL
  obtain ⟨H,hH,hcov⟩ := h L
  obtain ⟨j₀,C,hC⟩ := hH δ hp
  refine ⟨j₀,(1+C)*2^n,?_⟩
  intro j hj s T N hT
  have h₀ := pay_returns (K j) (H j) s u hT (show 0 < L by exact_mod_cast ht)
    (hcov j s T N hT)
  have h₁ : (N:ℝ) / L ≤ δ*N := by
    have h₂ := (div_lt_iff₀ hp).mp hL
    rw [div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right h₂.le (Nat.cast_nonneg (α:=ℝ) N)]
  have h₃ : visits n (K j) s T N / (2:ℝ)^n ≤ (δ*N+1)+(δ*N+C) :=
    h₀.trans (add_le_add (add_le_add h₁ le_rfl) (hC j hj s T N hT))
  apply ((div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp h₃).trans_eq
  unfold δ
  field_simp
  ring

end Model

end AffineEmbeddings
