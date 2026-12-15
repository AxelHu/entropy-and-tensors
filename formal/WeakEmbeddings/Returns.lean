import WeakEmbeddings.Marks

/-! A repeated marked state lifts to a pair of visits joined by a bounded pair of words. -/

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


variable {K : ℕ → Set (Emb E F)}

def returnEvent (m : World E F A) (K : ℕ → Set (Emb E F))
    (u : Bits n) (a : List Bool) (v : List A) (j : ℕ) :=
  K j ∩ m.through (List.ofFn u ++ a) v ⁻¹' K j

lemma rare_if_returns (u : Bits n)
    (h : ∀ L : ℕ, ∃ Q : ℕ → Set (Emb E F), m.Rare n Q ∧
      ∀ j, ∀ {θ : ℝ} {T B : ℕ} (e : m.Book θ T B) (l H W : ℕ) (a : Page B T) i,
        Distant T n L (e.marked a (K j) u l H W) i → e.visit a (Q j) l H W i) :
    m.Rare n K := by
  intro η hη
  let δ := η / (2 * (2*2^n))
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := exists_nat_gt ((n+1:ℕ)/δ)
  have ht : 0 < (L:ℝ) := lt_trans (by positivity) hL
  obtain ⟨Q,hQ,hcov⟩ := h L
  obtain ⟨j₀,C,hC⟩ := hQ δ hp
  refine ⟨j₀,((n+1:ℕ)+C)*(2*2^n),?_⟩
  intro j hj θ T B e l H W hw
  have h₁ : ((T:ℝ)/L+1)*(n+1:ℕ) ≤ δ*T+(n+1:ℕ) := by
    rw [add_mul,one_mul,div_mul_eq_mul_div]
    apply add_le_add_left
    rw [div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hp).mp hL).le
      (Nat.cast_nonneg (α:=ℝ) T)]
  have h₂ : visits (K j) e l H W / (2*2^n) ≤
      ((T:ℝ)/L+1)*(n+1:ℕ) + visits (Q j) e l H W := by
    apply (e.mark_visits _ u _ _ hw).trans
    unfold visits
    rw [← av_const (pages e) (((T:ℝ)/L+1)*(n+1:ℕ)),← av_add]
    apply av_le
    intro a _
    exact (distant_bound T n L (by exact_mod_cast ht) (e.marked a (K j) u l H W)).trans
      (add_le_add le_rfl (sum_le_sum fun i _ => pulse_mono (hcov j e l H W a i)))
  have h₃ := h₂.trans (add_le_add h₁ (hC j hj e l H W hw))
  apply ((div_le_iff₀ (by positivity : 0 < (2:ℝ)*2^n)).mp h₃).trans_eq
  unfold δ
  field_simp
  ring

lemma rare_if_lifts [Fintype A] (u : Bits n)
    (h : ∀ a v, m.Rare n (m.returnEvent K u a v)) : m.Rare n K := by
  apply rare_if_returns u
  intro L
  let I := short Bool L ×ˢ short A (m.delay*L)
  let D (p : List Bool × List A) := m.returnEvent K u p.1 p.2
  refine ⟨_,finite_rare I D (fun i _ => h i.1 i.2),?_⟩
  intro j θ T B e l H W a i hv
  obtain ⟨⟨⟨ho,hk⟩,he⟩,k,ht,hki,hl,⟨_,hk'⟩,_⟩ := hv
  obtain ⟨v,hv,he'⟩ := e.short_flow a ho.1 (by omega : i ≤ k) ht.le
    (by omega : k-i ≤ L)
  let w := frag a.2 (i+n) (k-i-n)
  have eq : List.ofFn u ++ w = frag a.2 i (k-i) := by
    unfold w
    rw [← he,← show frag a.2 i n = List.ofFn (block a.2 i n) by rfl,
      ← frag_cat,Nat.add_sub_of_le (by omega : n ≤ k-i)]
  refine ⟨ho,(w,v),mem_product.mpr ⟨mem_short.mpr ?_,hv⟩,hk,?_⟩
  · rw [show w.length = k-i-n from frag_length _ _ _];omega
  change m.through (List.ofFn u ++ w) v (e.state a l i) ∈ K j
  rw [through,eq,he',e.state_next a l (by omega : i ≤ k)]
  exact hk'

end World
end WeakEmbeddings
