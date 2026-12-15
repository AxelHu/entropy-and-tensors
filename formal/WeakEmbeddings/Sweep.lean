import WeakEmbeddings.Price

/-! Telescope by the terminal day, charging a linear fee only on flagged pages. -/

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


variable [FiniteDimensional ℝ F] [Fintype A]

def overhead (m : World E F A) (l W K : ℕ) :=
  ((W:ℝ)+l+1)*m.allowance + m.textRate*(4*(K:ℝ)+1)

namespace Book
variable (e : m.Book θ T B) {V K M : ℕ}

def value (l H W L K t : ℕ) (a : Page B T) :=
  Real.log #(e.canvas a l H W L t K)

lemma info_span (hv : V+W = T) (hw : 4*K ≤ W) (l : ℕ) :
    4*(K:ℝ)*(Real.log B - m.overhead l W K) ≤
      ∑ t ∈ range V, (e.infoAt l (t+4*K)-e.infoAt l t) := by
  rw [Model.telescope,show 4*(K:ℝ) = (#(range (4*K)):ℝ) by simp,← nsmul_eq_mul,
    ← sum_const]
  apply sum_le_sum
  intro i hi
  have := mem_range.mp hi
  have h₁ := e.infoAt_high (t:=i) (by omega) (by omega : i ≤ 4*K) l
  have h₂ := e.infoAt_low (by omega : V+i ≤ T) l
  have h₃ : ((T-(V+i-l):ℕ):ℝ) ≤ (W:ℝ)+l := by
    exact_mod_cast (by omega : T-(V+i-l) ≤ W+l)
  push_cast at h₁
  unfold overhead
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ m.allowance_nn]

lemma sweep (hv : V+W = T) (hw : 4*K ≤ W) (hp : 0 < M)
    (hM : ClusterAt m.ψ m.Y m.width M) (l H L : ℕ) :
    4*(K:ℝ)*(Real.log B - m.overhead l W K) ≤
      total (fun a t => e.value l H W L K t a) V +
      m.textRate*(4*(K:ℝ)+1)*e.fog l H W L V + V*(Real.log 2 + Real.log M) := by
  apply (e.info_span hv hw l).trans
  apply le_trans (sum_le_sum (fun t ht => e.infoAt_le hp hM
    (by have := mem_range.mp ht; omega : t+4*K ≤ T) l H W L))
  unfold toll value fog total
  simp only [av_add,av_mul,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  rw [mul_add (V:ℝ)]

end Book
end World
end WeakEmbeddings
