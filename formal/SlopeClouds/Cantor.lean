import SlopeClouds.Digits

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def dot (n i : ℕ) (z : ℝ) := bead n i + q n * z

lemma dot_mem (n i : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    dot n i z ∈ Set.Icc (0:ℝ) 1 := by
  have hq := q_pos n
  exact ⟨add_nonneg (bead_mem n i).1 (mul_nonneg hq.le hz.1),
    (add_le_add le_rfl (mul_le_of_le_one_right hq.le hz.2)).trans (bead_mem n i).2⟩

lemma dot_add (n m i j : ℕ) (hj : j < 2^m) (z : ℝ) :
    dot (n+m) (i*2^m+j) z = dot n i (dot m j z) := by
  simp only [dot,bead_add n m i j hj,q_add]
  ring

lemma split_index (n m : ℕ) {i : ℕ} (hi : i < 2^(n+m)) :
    ∃ a < 2^n, ∃ b < 2^m, i = a*2^m + b := by
  rw [pow_add] at hi
  exact ⟨i/2^m,(Nat.div_lt_iff_lt_mul (by positivity)).mpr hi,
    i%2^m,Nat.mod_lt _ (by positivity), by rw [mul_comm, Nat.div_add_mod]⟩

lemma join_index {n m i j : ℕ} (hi : i < 2^n) (hj : j < 2^m) :
    i*2^m+j < 2^(n+m) := by
  rw [pow_add]
  have h := Nat.mul_le_mul_right (2^m) hi
  rw [Nat.succ_mul] at h
  omega

def C := {x : ℝ | ∀ n : ℕ, ∃ i < 2^n, ∃ t ∈ Set.Icc (0:ℝ) 1, x = dot n i t}

lemma C_zero : 0 ∈ C := by
  intro n
  exact ⟨0,by positivity,0,Set.left_mem_Icc.mpr zero_le_one,by simp [dot]⟩

lemma C_mem {x : ℝ} (hx : x ∈ C) : x ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨i,_,t,ht,rfl⟩ := hx 0
  exact dot_mem _ _ ht

lemma C_compact : IsCompact C := by
  refine isCompact_Icc.of_isClosed_subset ?_ (fun _ hx => C_mem hx)
  have e : C = ⋂ n : ℕ, ⋃ i ∈ range (2^n), dot n i '' (Set.Icc (0:ℝ) 1) := by
    ext x
    simp [C,eq_comm]
  rw [e]
  apply isClosed_iInter
  intro n
  refine isClosed_biUnion_finset fun i _ => ?_
  exact (isCompact_Icc.image (show Continuous (dot n i) by unfold dot; fun_prop)).isClosed

lemma dot_C {n i : ℕ} (hi : i < 2^n) {z : ℝ} (hz : z ∈ C) : dot n i z ∈ C := by
  intro k
  rcases le_total n k with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨j,hj,t,ht,rfl⟩ := hz m
    exact ⟨_,join_index hi hj,t,ht,(dot_add _ _ _ _ hj _).symm⟩
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨a,ha,b,hb,rfl⟩ := split_index _ _ hi
    exact ⟨a,ha,_,dot_mem m b (C_mem hz),dot_add _ _ _ _ hb _⟩

lemma bead_C {n i : ℕ} (hi : i < 2^n) : bead n i ∈ C := by
  simpa [dot] using dot_C hi C_zero

lemma dot_split {y : ℝ} (hy : y ∈ C) (n m : ℕ) :
    ∃ i < 2^n, ∃ j < 2^m, ∃ z ∈ Set.Icc (0:ℝ) 1, y = dot n i (dot m j z) := by
  obtain ⟨k,hk,z,hz,rfl⟩ := hy (n+m)
  obtain ⟨a,ha,b,hb,rfl⟩ := split_index _ _ hk
  exact ⟨a,ha,b,hb,z,hz,dot_add _ _ _ _ hb _⟩

lemma dot_diff {n i j : ℕ} (hi : i < 2^n) (hj : j < 2^n)
    (hn : i ≠ j) {z t : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    2*q n ≤ |dot n i z - dot n j t| := by
  have hh := mul_le_mul_of_nonneg_left (show |z-t| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [hz.1,hz.2,ht.1,ht.2]) (q_pos n).le
  rw [← abs_of_pos (q_pos n)] at hh
  rw [← abs_mul] at hh
  have h := abs_sub_le (dot n i z - dot n j t) (0:ℝ) (q n * (z-t))
  rw [show dot n i z - dot n j t - q n * (z-t) = bead n i - bead n j by unfold dot;ring,
    sub_zero,zero_sub,abs_neg] at h
  linarith [bead_sep hi hj hn,abs_of_pos (q_pos n)]

end SlopeClouds
