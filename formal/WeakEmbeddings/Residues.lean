import WeakEmbeddings.Settle

/-! All residues modulo twice the change length share the same terminal price. -/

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

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {J U V M : ℕ}

lemma residues (h₀ : 0 ≤ h) (hC : 0 ≤ C) (hb : 0 < b) (hp : m.Price b C)
    (hc : m.Capped (θ*m.α^l) (4*K) P h) (hL : m.Enough h b C K L)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (hr : l ≤ R) (hh : n+R+J+l ≤ H) (hw : n+R+J+P ≤ W)
    (hn : R < n) (ht : t+W ≤ T) (U : ℕ) :
    e.value l H W (n+R+J) K t a +
      b/(2*n)*∑ k ∈ range (2*n), e.dues a l H W n U R J t k K δ ≤
      e.rent a l H W (n+R+J) t K h C := by
  have h (k : ℕ) := e.settle_day a h₀ hC hb hp hc hL h' hg ht hr hh hw
    (e.scheduled a hn.le l H W U J t k) (e.current_strip a l H W n U R J t k)
  have hs := sum_le_sum (s:=range (2*n)) fun k _ => h k
  rw [sum_add_distrib,← mul_sum,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
    at hs
  push_cast at hs
  have hh' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*n)
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)*n ≠ 0)]
  exact hs

lemma earnings (h₀ : 0 ≤ h) (hC : 0 ≤ C) (hb : 0 < b) (hp : m.Price b C)
    (hc : m.Capped (θ*m.α^l) (4*K) P h) (hL : m.Enough h b C K L)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (hr : l ≤ R) (hh : n+R+J+l ≤ H) (hw : n+R+J+P ≤ W)
    (hn : R < n) (hV : V+W = T) (hu : U+n+R+J ≤ V) :
    total (fun a t => e.value l H W (n+R+J) K t a) V +
      b/(2*n)*total (fun a i => e.wages a l H W n i δ K R J) U ≤
      V*(h*(4*(K:ℝ))+C) + (4*(K:ℝ)+1)*m.allowance*e.fog l H W (n+R+J) V := by
  have hx := sum_le_sum (s:=range V) fun t (ht : t ∈ range V) =>
    av_le (S:=univ) fun a _ => e.residues a h₀ hC hb hp hc hL h' hg hr hh hw hn
      (by have := mem_range.mp ht;omega : t+W ≤ T) U
  rw [e.collect (by omega : 0 < n) hu]
  unfold total fog
  unfold total
  unfold rent at hx
  simp only [av_add,av_mul,av_const (pages e),sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,← mul_sum] at hx
  rw [mul_add (V:ℝ)]
  exact hx

end Book
end World
end WeakEmbeddings
