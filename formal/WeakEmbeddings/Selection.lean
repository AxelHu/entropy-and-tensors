import WeakEmbeddings.Peaks
import WeakEmbeddings.Information

/-! Select a lag, then any observation horizon, and only then the memory depth. -/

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


structure Sample (m : World E F A) (θ : ℝ) where
  T : ℕ
  B : ℕ
  data : m.Book θ T B

def GoodSize (c : ℝ) (x : m.Sample θ) := c*x.T ≤ Real.log x.B

lemma Growth.often [Fintype A] {c : ℝ} (h : m.Growth θ c) :
    Often Sample.T (GoodSize (m:=m) (θ:=θ) c) := by
  intro N
  obtain ⟨T,hT,ha⟩ := h N
  obtain ⟨B,⟨p⟩,hB⟩ := ha T
  obtain ⟨e⟩ := book p
  exact ⟨⟨T,B,e⟩,hT,hB⟩

def CanSample (m : World E F A) (θ c η : ℝ) (l : ℕ) :=
  ∀ W D : ℕ, ∀ ε : ℝ, 0 < ε → ∃ H ≥ D, ∀ R : ℕ, ∃ T > R, ∃ B : ℕ, ∃ e : m.Book θ T B,
    c*T ≤ Real.log B ∧ e.misses H l ≤ η*T ∧ e.lacks H W ≤ ε*T

lemma Growth.select [Fintype A] {c η : ℝ} (h : m.Growth θ c)
    (hη : 0 < η) (d : ℕ) : ∃ l ≥ d, m.CanSample θ c η l := by
  obtain ⟨M,_,hc⟩ := m.clusters.bound _ m.Cpos
  obtain ⟨l,hl,Q,hq,hsub,h₁⟩ := peak h.often (fun x => x.data.barriers)
    (L:=0) (fun x j => by rw [zero_mul];exact x.data.barriers_nn j)
    (fun x => x.data.barriers_bound hc) hη d
  refine ⟨l,hl,?_⟩
  intro W D ε hε
  have hh := mul_pos (fine_pos (pow_pos (by decide : 0 < (2:ℕ)) W)) hε
  obtain ⟨H,hH,P,hp,hsub',h₂⟩ := peak hq (fun x j => -x.data.info j)
    (L:=-Real.log M) (U:=0)
    (fun x j => by rw [neg_mul];exact neg_le_neg (x.data.info_upper hc j))
    (fun x j => by rw [zero_mul];exact neg_nonpos.mpr (x.data.info_nn j)) hh (D+l)
  refine ⟨H,by omega,?_⟩
  intro R
  obtain ⟨N,hN⟩ := h₁ H (by omega)
  obtain ⟨K,hK⟩ := h₂ (H+W) (by omega)
  obtain ⟨x,hx,he⟩ := hp (N+K+R+W)
  have hq' := hsub' x he
  refine ⟨x.T,by omega,x.B,x.data,hsub x hq',?_,?_⟩
  · exact (x.data.misses_le (by omega : l ≤ H)).trans (hN x (by omega) hq')
  have h₃ := hK x (by omega) he
  rw [neg_sub_neg,mul_assoc] at h₃
  exact (mul_le_mul_iff_right₀ (fine_pos (by positivity : 0 < (2:ℕ)^W))).mp
    ((x.data.lacks_le H (by omega : W ≤ x.T)).trans h₃)

end World
end WeakEmbeddings
