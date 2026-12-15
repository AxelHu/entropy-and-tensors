import WeakEmbeddings.Budget
import WeakEmbeddings.Income
import WeakEmbeddings.CellBill

/-! A single fixed gain works for every normalization parameter. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def gain (m : World E F A) := Model.info m.has_branch.choose / 4

lemma gain_pos (m : World E F A) : 0 < m.gain :=
  div_pos (Model.info_pos m.has_branch.choose_spec.1) (by norm_num)

def Jump (m : World E F A) (θ δ : ℝ) (l n R J K : ℕ) :=
  ∀ s : m.Desk n, s.Valid θ l → s.many → s.f ∉ m.bad l n J →
    m.gain*K*n ≤ ∑ k ∈ range K, (s.load δ (R+(J+k)+K) - s.load δ (R+k+K))

lemma choose_jump [Fintype A] (m : World E F A) (ht : 0 < θ) (l R K : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n > R, ∀ J : ℕ, m.Jump θ δ l n R J K := by
  let D := m.has_branch.choose
  have hD : 0 < D := m.has_branch.choose_spec.1
  obtain ⟨c,hc,hb⟩ := m.has_branch.choose_spec.2
  have hv : 0 < Model.info D := Model.info_pos hD
  obtain ⟨t,ht'⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos hc (mul_pos ht (m.apow l))) m.dp) m.alt
  have hsmall := ((lt_div_iff₀ m.dp).mp ht').le
  obtain ⟨Q,hQ⟩ := Desk.cheap_labels (θ:=θ) (l:=l) m (R+2*K) hδ hv
  obtain ⟨u,hu⟩ := exists_nat_gt (4*Real.log 2 / Model.info D)
  let e := R+Q+u+3*t+1
  let n := D*e+t
  have he : e ≤ D*e := Nat.le_mul_of_pos_left _ hD
  have hbig : u+3*t ≤ D*e := le_trans (by unfold e;omega) he
  have hm : (u:ℝ)+3*t ≤ (D:ℝ)*e := by exact_mod_cast hbig
  have hl := (div_lt_iff₀ hv).mp hu
  refine ⟨n,by unfold n;unfold e at *;omega,?_⟩
  intro J s hs hmany hgood
  rw [mul_right_comm]
  conv_lhs => rw [mul_comm,← nsmul_eq_mul,← card_range K,← sum_const]
  apply sum_le_sum
  intro k hk
  have hco := hQ n (by unfold n;unfold e at *;omega) s hs hmany (R+k+K)
    (by have := mem_range.mp hk;omega)
  have hnew : s.f ∉ m.bad l n (R+(J+k)+K) := by
    rintro ⟨u,v,w,z,hneq,h₁,h₂,h₃,h₄,h₅⟩
    exact hgood ⟨u,v,w,z,hneq,h₁,h₂,h₃,Near.mono h₄ (m.pow_antitone (by omega)),h₅⟩
  have hfi := Desk.income hs hmany hb hD hc hsmall (show n = D*e+t from rfl) hnew δ
  have hn : (n:ℝ) = D*(e:ℝ)+t := by simp [n]
  change Model.info D / 4 * n ≤ _
  rw [hn] at hco ⊢
  linarith only [hco,hfi,hl,mul_le_mul_of_nonneg_right hm hv.le]

end World
end WeakEmbeddings
