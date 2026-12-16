import SlopeClouds.Cantor

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma outer_scale {r : ℝ} (hr : 0 < r) (h : r ≤ 1) :
    ∃ k, r ≤ q k ∧ q k < 4*r := by
  have hs := q_small hr
  let k := Nat.find hs
  have hk : q k < r := Nat.find_spec hs
  have hp : 0 < k := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,q_zero] at hk
    linarith
  refine ⟨k-1,le_of_not_gt (Nat.find_min hs (show k-1 < k by omega)),?_⟩
  rw [show q k = q (k-1)/4 by rw [←q_succ,Nat.sub_add_cancel hp]] at hk
  linarith

lemma inner_scale {R r : ℝ} (hr : 0 < r) (h : r ≤ R) :
    ∃ m, 16*R*q m ≤ r ∧ ((2^m:ℕ):ℝ) ≤ 8*(R/r)^(1/2:ℝ) := by
  have hR : 0 < R := hr.trans_le h
  obtain ⟨k,hk,hk'⟩ := outer_scale (r:=r/(16*R)) (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))
  refine ⟨k+1,?_,?_⟩
  · rw [q_succ]
    have h₀ := (lt_div_iff₀ (by positivity : (0:ℝ)<16*R)).mp
      (show q k < 4*r/(16*R) by linarith [show 4*(r/(16*R)) = 4*r/(16*R) by ring])
    linarith
  · have hs := (div_le_iff₀ (by positivity : (0:ℝ)<16*R)).mp hk
    have hs' : 4^k ≤ 16*(R/r) := by
      rw [← mul_div_assoc,le_div_iff₀ hr]
      have hh := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ 4^k by positivity)
      linarith [show (4:ℝ)^k * (q k * (16*R)) = 16*R by
        rw [← mul_assoc,mul_comm ((4:ℝ)^k),q_mul,one_mul]]
    push_cast
    rw [← Real.sqrt_eq_rpow,← sq_le_sq₀ (by positivity) (by positivity),
      mul_pow,Real.sq_sqrt (by positivity),← pow_mul,mul_comm (k+1),pow_mul]
    norm_num
    rw [pow_succ]
    linarith

lemma dot_close (n i m j : ℕ) {z t : ℝ}
    (hz : z ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |dot n i (dot m j z) - dot n i (dot m j t)| ≤ q n*q m := by
  have he : |z-t| ≤ 1 := by
    rw [abs_le];constructor <;> linarith [hz.1,hz.2,ht.1,ht.2]
  rw [show dot n i (dot m j z) - dot n i (dot m j t) = q n*q m*(z-t) by
    unfold dot;ring,abs_mul,abs_of_pos (mul_pos (q_pos _) (q_pos _))]
  exact mul_le_of_le_one_right (mul_pos (q_pos _) (q_pos _)).le he

lemma cantor_packing {ι : Type*} [Fintype ι] {r R z : ℝ} (hr : 0 < r) (h : r ≤ R)
    (hR : R ≤ 1) (hz : z ∈ C) (f : ι → ℝ) (hf : ∀ i, f i ∈ C)
    (hd : ∀ i, |f i-z| ≤ R) (he : ∀ i j, i ≠ j → r < 2*|f i-f j|) :
    (Fintype.card ι:ℝ) ≤ 8*(R/r)^(1/2:ℝ) := by
  obtain ⟨n,hn,hn'⟩ := outer_scale (hr.trans_le h) hR
  obtain ⟨m,hm,hm'⟩ := inner_scale hr h
  obtain ⟨a,ha,t,ht,ea⟩ := hz n
  choose A hA b hb T hT e using fun i => dot_split (hf i) n m
  have eq (i : ι) : A i = a := by
    by_contra ne
    have he' := dot_diff (hA i) ha ne (dot_mem m (b i) (hT i)) ht
    have hh := hd i
    rw [e,ea] at hh
    linarith [q_pos n]
  let g : ι → Fin (2^m) := fun i => ⟨b i,hb i⟩
  have hgi : Function.Injective g := by
    intro i j hij
    have eh : b i = b j := congrArg Fin.val hij
    by_contra hne
    have hh := he i j hne
    rw [e i,e j,eq,eq,eh] at hh
    linarith [dot_close n a m (b j) (hT i) (hT j),
      mul_le_mul_of_nonneg_right hn'.le (q_pos m).le,
      mul_pos (q_pos n) (q_pos m)]
  have hsize := Fintype.card_le_of_injective g hgi
  rw [Fintype.card_fin] at hsize
  exact (Nat.cast_le.mpr hsize).trans hm'

end SlopeClouds
