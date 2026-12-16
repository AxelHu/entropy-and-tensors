import PrunedPins.Gaps

/-! A covering definition in any metric space. Missing cells give a strict deficit. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Metric
noncomputable section

variable {X : Type*} [MetricSpace X]

def Cover (E : Set X) (r : ℝ) (S : Finset X) := ∀ y ∈ E, ∃ z ∈ S, dist y z ≤ r

def Upper (E : Set X) (s : ℝ) : Prop := 0 ≤ s ∧ ∃ C : ℝ, 0 < C ∧
  ∀ x ∈ E, ∀ r R : ℝ, 0 < r → r ≤ R → R ≤ 1 → ∃ S : Finset X,
  Cover (E ∩ closedBall x R) r S ∧ S.card ≤ C*(R/r)^s

def dimA (E : Set X) := sInf {s : ℝ | Upper E s}

theorem cover_steps {E : Set ℝ} {N : ℕ} (hN : 1 < N) (g : Gap E N)
    (k : ℕ) (a w : ℝ) (ha : 0 ≤ a) (hw : 0 < w) (sw : w ≤ 3) :
    ∃ S : Finset ℝ, S.card ≤ (N-1)^k ∧ Cover (E ∩ Set.Ico a (a+w)) (w/N^k) S := by
  classical
  induction k generalizing a w with
  | zero =>
    refine ⟨{a},by simp,?_⟩
    rintro y ⟨_,l,u⟩
    refine ⟨a,mem_singleton_self _,?_⟩
    rw [Real.dist_eq,abs_of_nonneg (by linarith),pow_zero,div_one];linarith
  | succ k ih =>
    have hn : 1 < (N:ℝ) := by exact_mod_cast hN
    have hp : 0 < (N:ℝ) := by linarith
    let t := w/N
    have ht : 0 < t := div_pos hw hp
    have st : t ≤ 3 := (div_le_self hw.le hn.le).trans sw
    obtain ⟨i,hi,miss⟩ := g a w ha hw sw
    let V := (range N).erase i
    have hc : V.card = N-1 := by
      unfold V
      rw [card_erase_of_mem (mem_range.mpr hi),card_range]
    have sel (j : ℕ) : ∃ S : Finset ℝ, S.card ≤ (N-1)^k ∧
          Cover (E ∩ cell a w N j) (t/N^k) S := ih (a+j*t) t (by positivity) ht st
    choose S sc sh using sel
    refine ⟨V.biUnion S,card_biUnion_le.trans ?_,?_⟩
    · have h := Finset.sum_le_card_nsmul V (fun j => (S j).card) ((N-1)^k)
        (fun j _ => sc j)
      simpa only [hc,smul_eq_mul,pow_succ'] using h
    · rintro y ⟨hy,hy'⟩
      obtain ⟨j,hj,e⟩ := select_cell hp hw hy'
      have hj' : j ≠ i := fun r => miss y (r ▸ e) hy
      obtain ⟨z,hz,d⟩ := sh j y ⟨hy,e⟩
      refine ⟨z,mem_biUnion.mpr ⟨j,mem_erase.mpr ⟨hj',mem_range.mpr hj⟩,hz⟩,?_⟩
      rw [pow_succ',show w/((N:ℝ)*N^k)=t/N^k by dsimp [t];ring]
      exact d

theorem branching {N : ℕ} (hN : 1 < N) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 1 ∧ ((N:ℝ)^s) = ((N-1:ℕ):ℝ) := by
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp := Real.log_pos hn
  have ha : 1 ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ N-1 by omega)
  have hb : ((N-1:ℕ):ℝ) < N := by exact_mod_cast (show N-1 < N by omega)
  have hc : (0:ℝ) < ((N-1:ℕ):ℝ) := by linarith
  refine ⟨Real.log ((N-1:ℕ):ℝ)/Real.log N,div_nonneg (Real.log_nonneg ha) hp.le,
    (div_lt_one hp).mpr (Real.log_lt_log hc hb),?_⟩
  rw [Real.rpow_def_of_pos (by positivity),mul_div_cancel₀ _ hp.ne',Real.exp_log hc]

theorem gap_dim {E : Set ℝ} {N : ℕ} (hN : 1 < N) (g : Gap E N)
    (hnn : ∀ y ∈ E, 0 ≤ y) : dimA E < 1 := by
  obtain ⟨s,hs,h,e⟩ := branching hN
  have hn : 1 < (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  refine lt_of_le_of_lt (csInf_le
    (show BddBelow {s | Upper E s} from ⟨0,fun _ p => p.1⟩)
      (show Upper E s from ?_)) h
  refine ⟨hs,(3*N:ℝ)^s,by positivity,?_⟩
  intro x _ r R hr hR t
  have rp := hr.trans_le hR
  obtain ⟨k,l,u⟩ := exists_nat_pow_near
    ((one_le_div hr).mpr (show r ≤ 3*R by linarith)) hn
  obtain ⟨S,sc,sh⟩ := cover_steps hN g (k+1) (max 0 (x-R)) (3*R)
    (le_max_left _ _) (by positivity) (by linarith)
  refine ⟨S,?_,?_⟩
  · rintro y ⟨hy,d⟩
    rw [mem_closedBall,Real.dist_eq,abs_sub_le_iff] at d
    obtain ⟨z,hz,f⟩ := sh y ⟨hy,max_le (hnn y hy) (by linarith),
      by linarith [le_max_right (0:ℝ) (x-R)]⟩
    refine ⟨z,hz,f.trans ?_⟩
    rw [div_le_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ hr).mp u]
  · have sc' : (S.card:ℝ) ≤ ((N-1:ℕ):ℝ)^(k+1) := by exact_mod_cast sc
    refine sc'.trans ?_
    rw [← e,← Real.rpow_mul_natCast hp.le,mul_comm s,
      Real.rpow_natCast_mul hp.le,← Real.mul_rpow (by positivity) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hs
    rw [pow_succ,show (3:ℝ)*N*(R/r)=3*R/r*N by ring]
    exact mul_le_mul_of_nonneg_right l hp.le

theorem pinned {x : Plane} (hx : x ∈ F) : dimA (Distances x) < 1 := by
  obtain ⟨N,hN,g⟩ := uniform_gap x hx
  exact gap_dim hN g (by rintro _ ⟨_,_,rfl⟩;exact dist_nonneg)
end

end PrunedPins
