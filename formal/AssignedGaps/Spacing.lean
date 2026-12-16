import AssignedGaps.Thinning

/-! Uniform interval budgets and charges on translated intervals. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

theorem cnt_sub {E : Times} {a b c d : ℤ} (ha : a ≤ c) (hb : d ≤ b) :
    count E c d ≤ count E a b := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi;simp only [mem_Ico] at hi ⊢;omega
  · exact fun i _ _ => hit_nn E i

theorem Spaced.window {E : Times} {R : ℤ} (h : Spaced E R)
    {a b : ℤ} (hab : b-a ≤ R) : count E a b ≤ 1 := by
  rw [cnt_eq_card]
  suffices #((Ico a b).filter (· ∈ E)) ≤ 1 by exact_mod_cast this
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [mem_filter,mem_Ico] at hx hy
  by_contra e
  have := h x hx.2 y hy.2 e
  exact (not_lt_of_ge this) (abs_lt.mpr (by omega))

theorem count_swap (E : Times) (a b c d : ℤ) :
    ∑ x ∈ Ico a b, count E (x+c) (x+d) =
    ∑ r ∈ Ico c d, count E (a+r) (b+r) := by
  calc ∑ x ∈ Ico a b, count E (x+c) (x+d)
       _ = ∑ x ∈ Ico a b, ∑ r ∈ Ico c d, hit E (x+r) := by
         apply sum_congr rfl;intro i _
         rw [sum_Ico_add,add_comm c i,add_comm d i];rfl
       _ = _ := by rw [sum_comm];simp_rw [sum_Ico_add'];rfl

theorem Spaced.global {E : Times} {R : ℤ} (hR : 0 < R) (h : Spaced E R)
    {a b : ℤ} (hab : a ≤ b) : count E a b ≤ (b-(a:ℝ))/R+1 := by
  have hp : 0 < (R:ℝ) := by exact_mod_cast hR
  have hh : (R:ℝ)*(count E a b-1) ≤ (b:ℝ)-a := by
    calc (R:ℝ)*(count E a b-1)
         _ = ∑ _ ∈ Ico 0 R, (count E a b - 1) := by
           rw [sum_const,nsmul_eq_mul,card_len hR.le];push_cast;ring
         _ ≤ ∑ r ∈ Ico 0 R, count E (a+r) (b+r) := by
           apply sum_le_sum;intro i hi
           simp only [mem_Ico] at hi
           have hu : count E a (a+i) ≤ 1 := h.window (by omega)
           have hl : count E a b ≤ count E a (b+i) := cnt_sub le_rfl (by omega)
           rw [←cnt_add E (show a ≤ a+i by omega) (show a+i ≤ b+i by omega)] at hl
           linarith
         _ = ∑ x ∈ Ico a b, count E (x+0) (x+R) := (count_swap E a b 0 R).symm
         _ ≤ ∑ _ ∈ Ico a b, (1:ℝ) := sum_le_sum fun i _ => h.window (by omega)
         _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,card_len hab]
  rw [← sub_le_iff_le_add,le_div_iff₀ hp,mul_comm]
  exact hh

def closeTo (E : Times) (q R : ℤ) : Times := {t | ∃ x ∈ E, |x-(t+q)| < R}

theorem nearby {E : Times} {R : ℤ} (q a b : ℤ) :
    count (closeTo E q R) a b ≤
       ∑ i ∈ Ico (-R) R, count E (a+q+i) (b+q+i) := by
  conv_rhs =>
    rhs
    ext i
    rw [add_assoc,add_assoc]
    unfold count
    rw [← sum_Ico_add']
  rw [sum_comm]
  apply sum_le_sum;intro t _
  by_cases ht : t ∈ closeTo E q R
  · rw [hit_yes ht]
    obtain ⟨x,hx,h⟩ := ht
    have hh : x-(t+q) ∈ Ico (-R) R := by exact mem_Ico.mpr ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2⟩
    have he := single_le_sum (f:=fun i => hit E (t+(q+i))) (fun _ _ => hit_nn _ _) hh
    dsimp only at he
    rw [show t+(q+(x-(t+q))) = x by omega, hit_yes hx] at he
    exact he
  · rw [hit_no ht];apply sum_nonneg;intro i _;apply hit_nn

theorem nearby_fit {E : Times} {R : ℤ} {r C : ℝ}
    (hf : Fits E r C) (hR : 0 < R) {a b : ℤ} (hab : a ≤ b) (q : ℤ) :
    count (closeTo E q R) a b ≤ 2*R*(r * (b-(a:ℝ)) + C) := by
  refine (nearby q a b).trans ?_
  calc ∑ i ∈ Ico (-R) R, count E (a+q+i) (b+q+i)
       _ ≤ ∑ _i ∈ Ico (-R) R, (r * (b-(a:ℝ)) + C) := by
         apply sum_le_sum;intro i _
         have := hf.upper (show a+q+i ≤ b+q+i by omega)
         push_cast at this;linarith
       _ = _ := by
         rw [sum_const,nsmul_eq_mul,card_len (show -R ≤ R by omega)]
         push_cast;ring
end

end AssignedGaps
