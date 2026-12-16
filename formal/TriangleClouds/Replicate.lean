import TriangleClouds.Nets
import TriangleClouds.Box

/-! Reiterating one good packing at a fixed ratio gives uniform lower bounds. -/
noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {K : Set Space} {t δ r : ℝ}

lemma repeated (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) (hd : 0 < δ) (hd' : δ < 1) (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = N K δ ^ n ∧
      ∃ f : I → Space, (∀ i, f i ∈ K) ∧
       ∀ i j, i ≠ j → 2*(t*δ/8)^n < dist (f i) (f j) := by
  let a := t*δ/8
  have ha : 0 < a := by unfold a;positivity
  have ha' : a ≤ 1 := by unfold a;nlinarith
  obtain ⟨g,hg,hg',hg''⟩ := scaled_selection h h' hf hb hd hd'
  induction n with
  | zero =>
    obtain ⟨z,hz⟩ := hf.nonempty
    exact ⟨Unit,inferInstance,by simp,fun _ => z,fun _ => hz,
      fun i j hn => (hn (Subsingleton.elim i j)).elim⟩
  | succ n ih =>
    obtain ⟨I,hI,hc,f,hf',hp⟩ := ih
    letI : Fintype I := hI
    refine ⟨Fin (N K δ) × I,inferInstance,by simp [hc,pow_succ'],fun i => g i.1 (f i.2),
      fun i => hg i.1 (hf' i.2),?_⟩
    rintro ⟨i,u⟩ ⟨j,v⟩ hn
    by_cases hij : i=j
    · obtain rfl := hij
      have huv : u ≠ v := fun e => hn (by rw [e])
      refine lt_of_lt_of_le ?_ (hg' i (f u) (f v))
      rw [pow_succ',mul_left_comm]
      exact mul_lt_mul_of_pos_left (hp u v huv) ha
    · refine lt_of_le_of_lt ?_ (hg'' i j hij (f u) (hf' _) (f v) (hf' _))
      exact mul_le_mul_of_nonneg_left
        (pow_le_of_le_one ha.le ha' (Nat.succ_ne_zero _)) (by norm_num)

lemma count_repeated (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) (hd : 0 < δ) (hd' : δ < 1)
    {n : ℕ} (hr : 0 < r) (hr' : r ≤ (t*δ/8)^n) :
    N K δ ^ n ≤ N K r := by
  obtain ⟨I,hI,hc,f,hf',hp⟩ := repeated h h' hf hb hd hd' n
  letI : Fintype I := hI
  have he := pack_lower hr.le f hf' (fun i j hn => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hr' (by norm_num)) (hp i j hn))
  rw [hc] at he
  simpa [N] using ENat.toNat_le_toNat he (finite_cover h h' hf hb hr)

lemma count_pos (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) (hr : 0 < r) : (1:ℝ) ≤ N K r := by
  have he : (0:ℕ∞) < ↑(N K r) := by
    rw [N,ENat.coe_toNat (finite_cover h h' hf hb hr)]
    exact externalCoveringNumber_pos_iff.mpr hf.nonempty
  have hp : 0 < N K r := by exact_mod_cast he
  exact_mod_cast (show 1 ≤ N K r from hp)

lemma log_lower (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) (hd : 0 < δ) (hd' : δ < 1)
    (hr : 0 < r) (hr' : r < 1) :
    Real.log (N K δ) / -Real.log (t*δ/8) * -Real.log r ≤
      Real.log (N K r) + Real.log (N K δ) := by
  let a := t*δ/8
  have ha : 0 < a := by unfold a;positivity
  have ha' : a < 1 := by unfold a;nlinarith
  have hh := crossed ha ha' hr
  have he := Nat.find_spec hh
  have hp : 0 < Nat.find hh := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,pow_zero] at he
    exact hr'.not_ge he
  let n := Nat.find hh - 1
  have hu : r < a^n := lt_of_not_ge (Nat.find_min hh (by unfold n;omega))
  have h₁ : 0 < -Real.log a := neg_pos.mpr (Real.log_neg ha ha')
  have h₂ : 1 ≤ (N K δ:ℝ) := count_pos h h' hf hb hd
  have h₃ := Real.log_le_log (pow_pos (lt_of_lt_of_le one_pos h₂) n)
    (show (N K δ:ℝ)^n ≤ N K r by exact_mod_cast count_repeated h h' hf hb hd hd' hr hu.le)
  rw [Real.log_pow] at h₃
  have h₄ := Real.log_le_log (pow_pos ha _) he
  rw [Real.log_pow,show Nat.find hh=n+1 by unfold n;omega] at h₄
  push_cast at h₄
  have h₅ := mul_le_mul_of_nonneg_left
    (show -Real.log r ≤ ((n:ℝ)+1)* -Real.log a by linarith)
    (div_nonneg (Real.log_nonneg h₂) h₁.le)
  rw [mul_comm ((n:ℝ)+1),←mul_assoc,div_mul_cancel₀ _ h₁.ne'] at h₅
  change Real.log (N K δ) / -Real.log a * -Real.log r ≤ _
  linarith

end TriangleClouds
