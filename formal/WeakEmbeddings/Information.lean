import WeakEmbeddings.Boundary

/-! Surprise of a past output given the input prefix: bounded total drift. -/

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


lemma av_page (f : Page B T → ℝ) :
    av univ f = av univ (fun a : Fin B => av univ (fun ω : Bits T => f (a,ω))) := by
  rw [← av_prod univ univ f,univ_product_univ]

open AdditiveGrowth

namespace Book
variable (e : m.Book θ T B)

def account (H i : ℕ) :=
  av univ (fun r : Fin B => av univ (surprise i (e.old r i H)))

def info (H : ℕ) := ∑ i ∈ range T, e.account H i

def lacks (H W : ℕ) := total (fun a i => pulse (¬ e.ready a i H W)) (T-W)

lemma account_nn (H i : ℕ) : 0 ≤ e.account H i := by
  apply av_nonneg
  intro r _
  apply av_nonneg
  intro ω _
  exact cost_nonneg (in_class (mem_univ ω) _)

lemma old_card {M : ℕ} (hc : ClusterAt m.ψ m.Y m.C M) (hi : i ≤ T)
    (r : Fin B) (H : ℕ) (ω : Bits T) :
    #((fibre univ (pre i) (pre i ω)).image (e.old r i H)) ≤ M := by
  obtain ⟨S,hS,hs⟩ := Node.lists hc (e.band.lev_pos (i-H)) (e.seed (r,ω) i)
  apply le_trans _ hS
  apply card_le_card
  intro v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have hv := e.valid (r,y) (show i-H ≤ T by omega)
  apply hs _ hv.1 _ hv.2
  have he : e.seed (r,ω) i = e.seed (r,y) i := by simp only [seed,(class_spec.mp hy).2]
  rw [he]
  apply (e.seed_bound (r,y) hi).trans
  exact mul_le_mul (le_add_of_nonneg_left m.radius_pos.le)
    ((e.band.lev i).1.trans (e.band.anti (Nat.sub_le i H))) (m.apow i).le m.Cpos.le

lemma info_nn (H : ℕ) : 0 ≤ e.info H := sum_nonneg fun i _ => e.account_nn H i

lemma info_upper {M : ℕ} (hc : ClusterAt m.ψ m.Y m.C M) (H : ℕ) :
    e.info H ≤ Real.log M * T := by
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← card_range T,← sum_const]
  unfold info
  apply sum_le_sum
  intro i hi
  apply av_bound ⟨⟨0,e.many⟩,mem_univ _⟩
  intro r _
  exact surprise_upper _ _ (e.old_card hc (mem_range.mp hi).le r H)

lemma zero_fee (H : ℕ) (hi : i ≤ H) : e.account H i = 0 := by
  have he : ∀ (r : Fin B) (x : Bits T), e.old r i H x = Sim.unit F := by
    intro r x
    rw [old,Nat.sub_eq_zero_of_le hi]
    exact (e.valid (r,x) (Nat.zero_le T)).1.top e.band.lev_zero
  have hx (r : Fin B) (x : Bits T) : surprise i (e.old r i H) x = 0 := by
    unfold surprise cost count
    have hh : fibre (fibre univ (pre i) (pre i x)) (e.old r i H) (e.old r i H x) =
        fibre univ (pre i) (pre i x) := by ext; simp [class_spec,he]
    rw [hh,div_self (real_card_pos ⟨x,in_class (mem_univ _) _⟩).ne',Real.log_one]
  simp [account,av,hx]

set_option maxHeartbeats 500000 in
lemma lose_one (H : ℕ) (hi : i+W ≤ T) :
    fine (2^W)*av univ (fun a => pulse (¬e.ready a i H W)) ≤
      e.account H i - e.account (H+W) (i+W) := by
  rw [av_page,account,account,← av_sub,← av_mul]
  apply av_le
  intro r _
  have he : e.old r (i+W) (H+W) = e.old r i H := by
    funext x; rw [old,old,show i+W-(H+W) = i-H by omega]
  rw [he]
  exact ready_deficit hi (e.old r i H)

lemma lacks_le (H : ℕ) (hw : W ≤ T) :
    fine (2^W)*e.lacks H W ≤ e.info H - e.info (H+W) := by
  have he : e.info (H+W) = ∑ i ∈ range (T-W), e.account (H+W) (i+W) := by
    have hh := sum_range_add (e.account (H+W)) W (T-W)
    rw [Nat.add_sub_of_le hw,sum_eq_zero (s:=range W)
      (fun i hi => e.zero_fee _ ((mem_range.mp hi).le.trans (Nat.le_add_left _ _))),zero_add] at hh
    simpa only [info,add_comm W] using hh
  rw [he,lacks,total,mul_sum]
  apply (sum_le_sum (fun i hi => e.lose_one H
    (show i+W ≤ T by have := mem_range.mp hi;omega))).trans
  rw [sum_sub_distrib]
  gcongr
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.sub_le _ _))
    (fun i _ _ => e.account_nn H i)
end Book
end World
end WeakEmbeddings
