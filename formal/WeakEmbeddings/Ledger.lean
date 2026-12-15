import WeakEmbeddings.Residues

/-! Combine the two history ledgers and cancel the length of a replaced interval. -/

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

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}

open AdditiveGrowth
open scoped Pointwise
variable {h b C : ℝ} {S : Finset F} {I : Finset ℕ} {X : Set F}


section
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

def bump (m : World E F A) (b : ℝ) (d : ℕ) := b*m.yieldRate d/32

lemma bump_pos (m : World E F A) (hb : 0 < b) (d : ℕ) : 0 < m.bump b d :=
  div_pos (mul_pos hb (m.yield_pos d)) (by norm_num)

end

def terminalFee (C : ℝ) (M : ℕ) := C + (Real.log 2 + Real.log M)

lemma terminalFee_nn (hC : 0 ≤ C) (M : ℕ) : 0 ≤ terminalFee C M :=
  add_nonneg hC (add_nonneg (Real.log_nonneg (by norm_num)) (Real.log_natCast_nonneg _))

variable [FiniteDimensional ℝ F] [Fintype A]

def burden (m : World E F A) := m.textRate + m.allowance

lemma burden_nn (m : World E F A) : 0 ≤ m.burden :=
  add_nonneg m.textRate_nn m.allowance_nn

namespace Book
variable (e : m.Book θ T B) {J U V M : ℕ} [FiniteDimensional ℝ E]

lemma ledger (h₀ : 0 ≤ h) (hC : 0 ≤ C) (hb : 0 < b) (hp : m.Price b C)
    (hc : m.Capped (θ*m.α^l) (4*K) P h) (hL : m.Enough h b C K L)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (hr : l ≤ R) (hh : n+R+J+l ≤ H) (hw : n+R+J+P ≤ W)
    (hn : R < n)
    (hjump : m.Jump θ δ l n R J K) (hdk : m.Tests d) (hK : m.Accurate K)
    (hd : d ≤ R) (hW : 4*K ≤ W) (hV : V+W = T) (hu : U+n+R+J ≤ V)
    (hpM : 0 < M) (hM : ClusterAt m.ψ m.Y m.width M)
    (hz : (T:ℝ)/2 + l + 5*e.misses H l + e.lacks H W +
       visits (m.bad l n J) e l H W ≤ U) :
    4*(K:ℝ)*(Real.log B - m.overhead l W K) + 16*m.bump b d*K*T ≤
      V*(h*(4*(K:ℝ))+terminalFee C M) +
      (4*(K:ℝ)+1)*m.burden*e.fog l H W (n+R+J) V := by
  have ha := e.harvest hjump (by omega : n+d ≤ W) hdk hK hd (by omega : U+W ≤ T)
    (by omega) hz
  have h₁ := e.sweep hV hW hpM hM l H (n+R+J)
  have h₂ := e.earnings h₀ hC hb hp hc hL h' hg hr hh hw hn hV hu
  have hpos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hgain : 16*m.bump b d*K*T = b/(2*n)*(m.yieldRate d*K*n*T) := by
    unfold bump
    field_simp
    ring
  rw [hgain,burden,terminalFee]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left ha
    (div_pos hb (mul_pos (by norm_num : (0:ℝ) < 2) hpos)).le]

end Book
end World
end WeakEmbeddings
