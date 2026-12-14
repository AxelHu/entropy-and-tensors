import PriceDigits.Exchange
import Mathlib.Data.Int.GCD
import Mathlib.Data.Finset.Max

/-! Active digits are independent in the sense of a unique subset-sum box. -/
noncomputable section
namespace PriceDigits

variable {E T W : Type*} [LinearOrder T] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime]

lemma small_cancel (H : AddSubgroup W) {x : W} (hx : p • x ∈ H)
    {a b : ℕ} (ha : a < p) (hb : b < p) (ab : a ≠ b)
    (diff : a • x - b • x ∈ H) : x ∈ H := by
  have cancel (k : ℕ) (hk : 0 < k) (kp : k < p) (hz : k • x ∈ H) : x ∈ H := by
    have co := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk kp)
    have eq := Nat.gcd_eq_gcd_ab p k
    rw [co.gcd_eq_one,Nat.cast_one] at eq
    nth_rw 1 [← one_zsmul x,eq]
    rw [add_smul,mul_comm (p:ℤ),mul_comm (k:ℤ),mul_smul,mul_smul,
      Nat.cast_smul_eq_nsmul ℤ,Nat.cast_smul_eq_nsmul ℤ]
    exact H.add_mem (H.zsmul_mem hx _) (H.zsmul_mem hz _)
  rcases lt_or_gt_of_ne ab with lt|lt
  · refine cancel (b-a) (by omega) (by omega) ?_
    rw [sub_nsmul _ lt.le,← sub_eq_add_neg,← neg_sub]
    exact H.neg_mem diff
  · refine cancel (a-b) (by omega) (by omega) ?_
    rw [sub_nsmul _ lt.le,← sub_eq_add_neg]
    exact diff

theorem inject [Fintype E] (f : E → W) (key : E → T)
    (unique : Function.Injective key) (ear : ∀ i, p • f i ∈ ahead f key i)
    {a b : E → ℕ} (ha : ∀ i, a i < p) (hb : ∀ i, b i < p)
    (active : ∀ i, a i ≠ b i → Active f key i)
    (eq : ∑ i, a i • f i = ∑ i, b i • f i) : a = b := by
  classical
  by_contra ne
  let s := Finset.univ.filter fun i => a i ≠ b i
  have h : s.Nonempty := by
    by_contra he
    exact ne (funext fun i => by by_contra hn;exact he ⟨i,by simp [s,hn]⟩)
  obtain ⟨i,hi,sm⟩ := Finset.exists_min_image s key h
  have ani : a i ≠ b i := (Finset.mem_filter.mp hi).2
  refine active i ani (small_cancel (ahead f key i) (ear i) (ha i) (hb i) ani ?_)
  have su : ∑ j, (a j • f j - b j • f j) = 0 := by
    rw [Finset.sum_sub_distrib,eq,sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at su
  rw [eq_neg_of_add_eq_zero_left su]
  refine (ahead f key i).neg_mem ((ahead f key i).sum_mem ?_)
  intro j hj
  by_cases d : a j = b j
  · simp [d]
  have jk := (sm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩)).lt_of_ne
    (fun e => (Finset.mem_erase.mp hj).1 (unique e).symm)
  have m : f j ∈ ahead f key i := AddSubgroup.subset_closure ⟨j,jk,rfl⟩
  exact (ahead f key i).sub_mem ((ahead f key i).nsmul_mem m _) ((ahead f key i).nsmul_mem m _)

end PriceDigits
