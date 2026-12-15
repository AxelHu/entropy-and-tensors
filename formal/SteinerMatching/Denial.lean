import SteinerMatching.Cuts

/-! A collection of sufficient distance and variance inequalities. -/
noncomputable section
open Finset
namespace SteinerMatching.Table
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)
variable (a : Table ι)
set_option maxHeartbeats 1500000

lemma avg_upper (hk : 0 < k) : 2*total a.x/k ≤ 2*(1-1/k)-2*alpha k*a.Z := by
  unfold alpha
  field_simp
  linarith only [a.upper]

lemma gap_cases {s : Finset ι} (ho : Odd s.card) (he : Even (Fintype.card ι))
    (h : 3 ≤ s.card) (hu : s.card ≤ sᶜ.card) :
    (s.card:ℝ)=3 ∨ (s.card:ℝ)=5 ∧ (k=10 ∨ 12 ≤ k) ∨ 7 ≤ (s.card:ℝ) := by
  rw [card_compl] at hu
  obtain ⟨b,hb⟩ := ho
  obtain ⟨c,hc⟩ := he
  norm_cast
  omega

lemma low_card {d : ℕ} (hk : 6 ≤ k) (hd : 3 ≤ d) (hz : 0 < a.Z)
    (hv : bill d a.Z*a.W ≤ a.variance) : d+2 ≤ Fintype.card ι := by
  by_contra! h
  have hq : k ≤ d+1 := by exact_mod_cast show Fintype.card ι ≤ d+1 by omega
  have hr : 0 < k := by linarith
  have hD : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hd' : 0 < (d:ℝ)+1 := by positivity
  have hb := den_bounds hD (show (4:ℝ) ≤ 9/2 by norm_num) hz.le le_rfl
  have hg := (mul_le_mul_of_nonneg_right a.W_lower hb.1.le).trans (a.first hv)
  have hx : (k-1)*2 ≤ k*(2*d/(d+1)) := by
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hd').2 (by linarith)
  have hu : den d a.Z (9/2) > 2*d/(d+1)-1 := by
    have hp : 2*(d:ℝ)/(d+1) < 2 := (div_lt_iff₀ hd').2 (by linarith)
    have hm : 0 ≤ 2*(d:ℝ)/(d+1) := by positivity
    unfold den bill
    linarith only [mul_nonneg hm (sq_nonneg a.Z),mul_lt_mul_of_pos_right hp hz,hz]
  have hn : k*den d a.Z (9/2) ≤ k-2 :=
    le_of_mul_le_mul_left (by linarith only [hg]) hr
  linarith only [hn,hx,mul_lt_mul_of_pos_left hu hr]

lemma forbid {d : ℕ} (hd : 3 ≤ d) (he : Even (Fintype.card ι))
    (hz : 0 < a.Z) (hv : bill d a.Z*a.W ≤ a.variance)
    (hh : bill d a.Z/(1-alpha k*a.Z) ≤ 2*total a.x/k)
    (hpay : (∑ s, a.z s*cross s a.g) ≤ ((8-4*a.Z)*bill d a.Z)*a.Z)
    (hcut : ∀ s, 0 < a.z s → Odd s.card ∧ s.card ≤ sᶜ.card)
    (hneg : ∀ s : Finset ι, 0 < a.z s →
      (s.card:ℝ)*total a.x + (k-2*s.card)*k/s.card*inside s a.x ≤ k*cross s a.x)
    (hcenter : ∀ s : Finset ι, (s.card:ℝ)*(factor d*(1-a.Z))-2*inside s a.x ≤ cross s a.x)
    (htri : ∀ s, 0 < a.z s → s.card=3 →
      3*(factor d*(1-a.Z))+2/3*cross s a.rebate-2*inside s a.x ≤ cross s a.x) :
    False := by
  obtain ⟨s,hs,hcheap⟩ := a.split_exists hz hpay
  obtain ⟨ht,hn⟩ := a.sides s hs
  obtain ⟨ho,hl⟩ := hcut _ hs
  have hst : 3 ≤ (s.card:ℝ) := by exact_mod_cast ht
  have hsn : (s.card:ℝ) ≤ sᶜ.card := by exact_mod_cast hl
  have hk : 6 ≤ k := by linarith [side_sum s]
  have hk' : 0 < k := by linarith
  have ht' : 0 < (s.card:ℝ) := by linarith
  have hmin : 2*(s.card:ℝ) ≤ k := by linarith [side_sum s]
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  let e := bill d a.Z/(1-alpha k*a.Z)
  have hp : (s.card:ℝ)*k*e/2+(k-2*s.card)*k/s.card*inside s a.x ≤ k*cross s a.x := by
    have h₁ : e*k ≤ 2*total a.x := (le_div_iff₀ hk').mp hh
    linarith only [mul_le_mul_of_nonneg_left h₁ ht'.le,hneg s hs]
  have hb := joint_estimate (p:=0) hk' ht' hmin hp
    (by rw [add_zero];exact hcenter s)
  rw [mul_zero,add_zero] at hb
  rcases gap_cases ho he ht hl with hthree|hbig
  · have he3 : s.card = 3 := by exact_mod_cast hthree
    have hm := joint_estimate hk' ht' hmin hp (show (s.card:ℝ)*(factor d*(1-a.Z))+
        2/3*cross s a.rebate-2*inside s a.x ≤ cross s a.x by rw [hthree];exact htri s hs he3)
    rw [hthree,show (2:ℝ)*3=6 by norm_num] at hb hm
    change floorD k d a.Z ≤ _ at hb
    change floorD k d a.Z + _ ≤ _ at hm
    apply no_triple (z:=a.Z) (W:=a.W) (C:=cross s a.g) _ he (a.low_card hk hd hz hv)
    refine ⟨hk,hd',hz.le,a.cap_small hk,a.W_lower,a.first hv,a.next hv,
      hh.trans (a.avg_upper hk'),?_,?_,hcheap⟩
    · have hl' := a.rebate_le s
      rw [hthree] at hl'
      have hu := a.rebate_nonneg s
      have hmin' := min_le_right (0:ℝ) (5/3-16/k)
      have hn' := min_le_left (0:ℝ) (5/3-16/k)
      unfold tri
      have hi : 4*((1-6/k)*(2/3*cross s a.rebate))-cross s a.rebate =
          (5/3-16/k)*cross s a.rebate := by ring
      linarith only [a.cross_one hs,hm,hi,
        mul_le_mul_of_nonneg_right hmin' hu,mul_le_mul_of_nonpos_left hl' hn']
    · intro h b hh' h₀ hj
      linarith only [hb,a.triple_ratios s hs he3 h b hh' h₀ hj]
  · exact (not_lt_of_ge hcheap) (not_triple hmin hbig hd' hz (a.cap_small hk)
      hb (a.cross_coarse hs) (by linarith only [a.cross_one hs,a.rebate_le s]))

end SteinerMatching.Table
