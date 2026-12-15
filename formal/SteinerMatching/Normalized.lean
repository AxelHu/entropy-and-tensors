import SteinerMatching.Matching
import SteinerMatching.Metric
import SteinerMatching.Euclidean

/-! Scale the dual certificate. A zero vertex price gives a center directly. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι}
variable (a : Opt D p)
include a

lemma Opt.at_zero (he : Even (Fintype.card ι)) (hr : ∀ i, D i i=0) {v : ι}
    (hv : p.1 v=0) : (∑ i, D i v) ≤ expense p := by
  have hu (i : ι) : D i v ≤ p.1 i-price p.2 i v := by
    by_cases h : i=v
    · subst i;simp [hr,hv]
    simpa [edge_val,hv] using a.upper i v h
  have hz : (∑ s, p.2 s) ≤ ∑ i, price p.2 i v := by
    unfold price
    rw [sum_comm]
    apply sum_le_sum
    intro s _
    rcases (a.pos s).eq_or_lt with h|h
    · simp [← h]
    have hs := a.priced h
    obtain ⟨x,hx⟩ := card_pos.mp hs.pos
    obtain ⟨y,hy⟩ := card_pos.mp (odd_compl he hs).pos
    rw [← mul_sum]
    apply le_mul_of_one_le_right h.le
    by_cases hi : v∈s
    · exact le_trans (le_of_eq (by simp [sep,mem_compl.mp hy,hi] : 1=sep s y v))
        (single_le_sum (f:=fun i => sep s i v) (fun _ _ => sep_nonneg _ _ _) (mem_univ _))
    exact le_trans (le_of_eq (by simp [sep,hx,hi] : 1=sep s x v))
      (single_le_sum (f:=fun i => sep s i v) (fun _ _ => sep_nonneg _ _ _) (mem_univ _))
  have h := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_sub_distrib] at h
  rw [expense_val];linarith only [h,hz]

variable (he : Even (Fintype.card ι)) (hpos : ∀ i, 0 < p.1 i)
  (sym : ∀ i j, D i j=D j i) (tr : ∀ i j l, D i l ≤ D i j+D j l)
  (hr : ∀ i, D i i=0) (hk : 2 < Fintype.card ι)

include he hpos sym tr hr hk
lemma Opt.normal {t : ℝ} (ht : 0 < t) (hR : t*(∑ i, p.1 i)=1) :
    ∃ b : Table ι, (∀ i, b.r i=t*p.1 i) ∧ (∀ s, b.z s=t*p.2 s) ∧
      (∀ i j, b.x i j=t*D i j) := by
  have hb (i j) : Edge (t*p.1 i) (t*p.1 j) (t*D i j)
      (price (fun s => t*p.2 s) i j) := by
    have hp : price (fun s => t*p.2 s) i j=t*price p.2 i j := by
      simp [price,mul_sum,mul_assoc]
    rw [hp]
    have hq : 0 ≤ price p.2 i j := sum_nonneg fun s _ => mul_nonneg (a.pos s) (sep_nonneg s i j)
    refine ⟨mul_pos ht (hpos _),mul_pos ht (hpos _),mul_nonneg ht.le hq,?_,?_⟩
    · rw [← mul_sub,abs_mul,abs_of_pos ht,← mul_add]
      exact mul_le_mul_of_nonneg_left (a.lower sym tr hr hk i j) ht.le
    rw [← mul_add,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ ht.le
    by_cases hn : i=j
    · subst j;rw [hr,price_refl];linarith [hpos i]
    exact a.upper _ _ hn
  have hside (s : Finset ι) (h : 0 < t*p.2 s) : 3 ≤ s.card ∧ 3 ≤ sᶜ.card := by
    have ha := (mul_pos_iff_of_pos_left ht).mp h
    exact ⟨a.large ha,(a.large ha).trans (a.orientation he ha)⟩
  refine ⟨⟨(fun i => t*p.1 i),(fun s => t*p.2 s),(fun i j => t*D i j),
    by rw [← mul_sum,hR],(fun s => mul_nonneg ht.le (a.pos _)),hside,hb,
    (fun i j => by dsimp only;rw [sym]),(fun i => by dsimp only;rw [hr,mul_zero])⟩,?_,?_,?_⟩ <;> intros <;> rfl

end SteinerMatching.Dual
