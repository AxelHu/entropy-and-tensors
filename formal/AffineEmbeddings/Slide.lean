import AffineEmbeddings.Age

/-! A uniform linear income across a sufficiently long, finite list of ages. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}

def collected (p : m.Palette δ) (s : m.State) (ω : Bits T) (n K R J M : ℕ) :=
  ∑ i ∈ range M, ∑ j ∈ range J, amount p s ω (2*n*i) n (R+j) K

section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def income (m : Model E F A) (d : ℕ) := info m.has_branch.choose / (4*(2:ℝ)^d)

lemma income_pos (m : Model E F A) (d : ℕ) : 0 < m.income d :=
  div_pos (info_pos m.has_branch.choose_spec.1) (by positivity)

end

variable [Fintype A]

lemma jump {j D e : ℕ} (hb' : m.Branch D) (hD : 0 < D) (he : n = D*e)
    (hc : ∀ s : m.State, ∀ q ≤ R + 2*K, load p s n q ≤ n*info D/2)
    (hf : m.D*m.α^J ≤ m.α^j) (s : m.State) :
    (K:ℝ)*(n*info D)*(1/2-pulse (s.emb ∈ m.bad n j)) ≤
    ∑ k ∈ range K, (load p s n (R+(J+k)+K) - load p s n (R+k+K)) := by
  rw [mul_assoc,← nsmul_eq_mul,← card_range K,← sum_const,card_range]
  apply sum_le_sum
  intro k hk
  have h := hc s (R+k+K) (by have := mem_range.mp hk;omega)
  by_cases hb : s.emb ∈ m.bad n j
  · have h' : 0 ≤ load p s n (R+(J+k)+K) := entropy_nonneg _ _
    rw [pulse,if_pos hb]
    linarith only [h,h']
  rw [pulse,if_neg hb]
  have hl := load_lower p hb
    ((mul_le_mul_of_nonneg_left (m.pow_antitone (show J ≤ R+(J+k)+K by omega)) m.dp.le).trans hf)
    hb' hD he
  linarith only [h,hl]

lemma slide [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (p : m.Palette δ) (hd : m.Tests d) (hK : 0 < K)
    (hnr : m.NoReturn) (hr : d ≤ R) :
    ∃ n : ℕ, R < n ∧ ∃ J : ℕ, ∃ C : ℝ, ∀ M T : ℕ, 2*n*M+(R+J) ≤ T →
      ∀ s : m.State, m.income d * K * n * M - C ≤
        av (univ : Finset (Bits T)) (fun ω => collected p s ω n K R J M) := by
  let D := m.has_branch.choose
  have hD : 0 < D := m.has_branch.choose_spec.1
  have hb' : m.Branch D := m.has_branch.choose_spec.2
  obtain ⟨Q,hQ⟩ := coarse p (R+2*K) (info_pos hD)
  let n := D*(R+Q+1)
  have hn' : R+Q+1 ≤ n := Nat.le_mul_of_pos_left _ hD
  have hn : 0 < n := by omega
  have hc := hQ n (by omega)
  obtain ⟨j,C,hrar⟩ := bad_rare hnr hn (1/4) (by norm_num)
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (div_pos (m.apow j) m.dp) m.alt
  have hf : m.D*m.α^J ≤ m.α^j := by rw [mul_comm]; exact (lt_div_iff₀ m.dp).mp hJ |>.le
  let b := (K:ℝ)*(n*info D)
  have hb : 0 ≤ b := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (info_pos hD).le)
  refine ⟨n,by omega,J,b*C/(2:ℝ)^d,?_⟩
  intro M T ht s
  let loss := fun (ω : Bits T) (i : ℕ) => pulse ((atDay s ω (2*n*i)).emb ∈ m.bad n j)
  have hs (i : ℕ) (hi : i ∈ range M) :
      av univ (fun ω : Bits T => b*(1/2-loss ω i)) ≤
      (2:ℝ)^d * av univ (fun ω : Bits T =>
        ∑ j ∈ range J, amount p s ω (2*n*i) n (R+j) K) := by
    have hm := valid_mark (mem_range.mp hi) (le_refl (2*n*M))
    exact le_trans (av_le (fun ω _ => jump hb' hD (show n = D*(R+Q+1) from rfl) hc hf (atDay s ω (2*n*i))))
      (ages p s hd hK hr (by omega))
  have hu := sum_le_sum hs
  rw [← av_sum,← mul_sum,← av_sum] at hu
  have hid (ω : Bits T) : ∑ i ∈ range M, b*(1/2-loss ω i) =
      b*(M*(1/2)-∑ i ∈ range M,loss ω i) := by
    rw [← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  simp_rw [hid] at hu
  rw [av_mul,av_sub,av_const univ_nonempty] at hu
  have hv := hrar j le_rfl s T M (by omega)
  change av univ (fun ω : Bits T => ∑ i ∈ range M,loss ω i) ≤ _ at hv
  change _ ≤ (2:ℝ)^d * av (univ : Finset (Bits T)) (fun ω => collected p s ω n K R J M) at hu
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^d by positivity)
  apply le_trans _ hu
  apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left hv _) hb)
  unfold income b D
  field_simp
  exact le_of_eq (by ring)

end Model
end AffineEmbeddings
