import OscillatingBox.Attractor

/-! The diagonal interval and the two independent binary strings above it. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma binary_split {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ u : Bool, ∃ y ∈ Set.Icc (0:ℝ) 1, (y + bit u) / 2 = t := by
  rcases ht with ⟨h1,h2⟩
  by_cases h : t ≤ 1/2
  · exact ⟨false, 2*t, ⟨by linarith,by linarith⟩,by norm_num [bit]⟩
  · exact ⟨true, 2*t-1, ⟨by linarith,by linarith⟩,by norm_num [bit]⟩

variable {t : ℝ} {K : Set Plane}

lemma segment_approx (h : Fixed (F t) K) (h0 : (0,0) ∈ K)
    (n : ℕ) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ p ∈ K, dist (x,x) p ≤ s n := by
  induction n generalizing x with
  | zero =>
    refine ⟨(0,0),h0,?_⟩
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_nonneg hx.1] using hx.2
  | succ n ih =>
    obtain ⟨u,y,hy,he⟩ := binary_split hx
    obtain ⟨p,hp,hp'⟩ := ih y hy
    have hC : F t (.inr u) (y,y) = (x,x) := by simp [F,he]
    refine ⟨_, h.step (.inr u) hp, ?_⟩
    rw [← hC,s_add,s_one]
    exact (F_contract t _ _ _).trans (by linarith)

lemma segment (h : Fixed (F t) K) (h0 : (0,0) ∈ K)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : (x,x) ∈ K := by
  rw [← h.compact.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (s_tendsto.eventually (gt_mem_nhds hε)).exists
  obtain ⟨p,hp,hp'⟩ := segment_approx h h0 n x hx
  exact ⟨p,hp,hp'.trans_lt hn⟩

lemma first_bit {r i : ℕ} (h : i < 2^(r+1)) :
    ∃ u : Bool, ∃ j : ℕ, j < 2^r ∧ (i:ℝ) = j + bit u * 2^r := by
  rw [pow_succ] at h
  by_cases h' : i < 2^r
  · exact ⟨false,i,h',by simp [bit]⟩
  · have ht : i = i-2^r + 2^r := by omega
    exact ⟨true,i-2^r,by omega,by simp [bit]; exact_mod_cast ht⟩

def pt (t : ℝ) (r i j : ℕ) (x : ℝ) : Plane :=
  (x * s (2*r), ((i:ℝ)+t*j+x) * s r)

lemma family (h : Fixed (F t) K) (r : ℕ) {i j : ℕ}
    (hi : i < 2^r) (hj : j < 2^r) {x : ℝ} (hx : (x,x) ∈ K) :
    pt t r i j x ∈ K := by
  induction r generalizing i j with
  | zero =>
    have hi' : i = 0 := by simpa using hi
    have hj' : j = 0 := by simpa using hj
    simpa [pt,hi',hj'] using hx
  | succ r ih =>
    obtain ⟨u,i',hi',hi''⟩ := first_bit hi
    obtain ⟨v,j',hj',hj''⟩ := first_bit hj
    have ht : pt t (r+1) i j x = F t (.inl (u,v)) (pt t r i' j' x) := by
      simp only [pt,F,hi'',hj'',Nat.mul_add,Nat.mul_one,s_add,s_one]
      have h2 : s 2 = 1/4 := by norm_num [s]
      ext <;> simp only [h2]
      · ring
      · linear_combination (bit u/2 + t*bit v/2) * mul_s r
    rw [ht]
    exact h.step _ (ih hi' hj')

end OscillatingBox
