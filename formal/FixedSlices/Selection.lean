import SimilarityDimension.Saturation

/-! A compactness-free rank selection step for almost minimizing kernels. -/

noncomputable section
namespace FixedSlices
open Module
open scoped Classical

variable {I E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Space (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Submodule ℝ E

structure Prices (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  D : ℝ
  ok : Space E → Prop
  q : I → Space E → ℝ
  upper : ∀ i, q i ⊥ ≤ D
  lower : ∀ i V, ok V → q i ⊥ ≤ q i V
  near : ∀ t : ℝ, 0 < t → ∃ i, D - t < q i ⊥
  live : ∀ i, ∃ V, ok V ∧ 1 ≤ finrank ℝ V ∧ q i V ≤ q i ⊥
  join : ∀ i V W, ok V → ok W →
    ok (V ⊔ W) ∧ q i (V ⊔ W) + q i ⊥ ≤ q i V + q i W
  midpoint : ∀ (k : ℕ) (t η : ℝ), 0 < t → 0 < η →
    (∀ i, D - η < q i ⊥ → ∃ V, ok V ∧ k ≤ finrank ℝ V ∧ q i V ≤ q i ⊥ + t) →
    ∀ i j, D - η < q i ⊥ → D - η < q j ⊥ →
    ∃ V, ok V ∧ k ≤ finrank ℝ V ∧ q i V + q j V ≤ 2*(D+t)

namespace Prices
variable (P : Prices I E)

def Uniform (k : ℕ) :=
  ∀ t : ℝ, 0 < t → ∃ η : ℝ, 0 < η ∧ ∀ i, P.D - η < P.q i ⊥ →
    ∃ V, P.ok V ∧ k ≤ finrank ℝ V ∧ P.q i V ≤ P.q i ⊥ + t

def Scarce (k : ℕ) (c : ℝ) (i : I) :=
  ∀ V, P.ok V → P.q i V ≤ P.q i ⊥ + c → finrank ℝ V ≤ k

lemma start : P.Uniform 1 := by
  intro t ht
  refine ⟨1,one_pos,fun i _ => ?_⟩
  obtain ⟨V,h,hk,he⟩ := P.live i
  exact ⟨V,h,hk,by linarith⟩

lemma rank_choice :
    ∃ k : ℕ, 1 ≤ k ∧ P.Uniform k ∧ ∃ c : ℝ, 0 < c ∧
      ∀ η : ℝ, 0 < η → ∃ i, P.D - η < P.q i ⊥ ∧ P.Scarce k c i := by
  have hb (k : ℕ) (h : P.Uniform k) : k ≤ finrank ℝ E := by
    obtain ⟨t,ht,hs⟩ := h 1 one_pos
    obtain ⟨i,hi⟩ := P.near t ht
    obtain ⟨V,_,hv,_⟩ := hs i hi
    exact hv.trans V.finrank_le
  let k := Nat.findGreatest P.Uniform (finrank ℝ E)
  have hn : ¬ P.Uniform (k+1) := by
    intro h
    exact (Nat.lt_irrefl k) (Nat.le_findGreatest (hb _ h) h)
  refine ⟨k,Nat.le_findGreatest (hb 1 P.start) P.start,
    Nat.findGreatest_spec (hb 1 P.start) P.start,?_⟩
  unfold Uniform at hn
  push Not at hn
  obtain ⟨c,hc,hh⟩ := hn
  refine ⟨c,hc,fun η hη => ?_⟩
  obtain ⟨i,hi,hs⟩ := hh η hη
  refine ⟨i,hi,fun V hv he => ?_⟩
  exact not_lt.mp (fun h => (hs V hv h).not_ge he)

lemma unique {k : ℕ} {c : ℝ} {i : I} (h : P.Scarce k c i)
    {V W : Space E} (hv : P.ok V) (hw : P.ok W)
    (kv : k ≤ finrank ℝ V) (kw : k ≤ finrank ℝ W)
    (ev : P.q i V ≤ P.q i ⊥ + c/2) (ew : P.q i W ≤ P.q i ⊥ + c/2) :
    V = W := by
  obtain ⟨ha,he⟩ := P.join i V W hv hw
  have hl := h _ ha (by linarith)
  exact (Submodule.eq_of_le_of_finrank_le le_sup_left (hl.trans kv)).trans
    (Submodule.eq_of_le_of_finrank_le le_sup_right (hl.trans kw)).symm

lemma pair {k : ℕ} (hk : P.Uniform k) (c : ℝ) (hc : 0 < c) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, P.D - r < P.q i ⊥ → P.D - r < P.q j ⊥ →
      ∃ V, P.ok V ∧ k ≤ finrank ℝ V ∧ P.q i V ≤ P.q i ⊥ + c/2 ∧
        P.q j V ≤ P.q j ⊥ + c/2 := by
  obtain ⟨η,hη,hs⟩ := hk (c/8) (by positivity)
  refine ⟨min η (c/8),by positivity,fun i j hi hj => ?_⟩
  rw [sub_lt_comm,lt_min_iff] at hi hj
  obtain ⟨V,hv,kv,he⟩ := P.midpoint k (c/8) η (by positivity) hη hs i j
    (sub_lt_comm.mp hi.1) (sub_lt_comm.mp hj.1)
  have li := P.lower i V hv
  have lj := P.lower j V hv
  exact ⟨V,hv,kv,by linarith [hi.2,hj.2],by linarith [hi.2,hj.2]⟩

end Prices
end FixedSlices
