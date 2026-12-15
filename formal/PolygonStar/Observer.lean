import PolygonStar.Local

/-! Every observer is credited for at least its own atom,
including when some directions repeat. -/
open Real Finset PlanarStar
open PlanarStar.Panel (Vec)
noncomputable section
namespace PolygonStar.Contact
set_option maxHeartbeats 840000
variable {ι : Type} [Fintype ι]

theorem qualified (x a : ι → ℝ) (z : Vec 2) :
    Qualified (fun t => test x a z t 0 - if t=0 then reward x a z else 0) := by
  intro p q r hp hpq hqr hr hu hv hw
  have hq : q ≠ 0 := (hp.trans_lt hpq).ne'
  have hr' : r ≠ 0 := ((hp.trans_lt hpq).trans hqr).ne'
  simp only [if_neg hq,if_neg hr',sub_zero]
  by_cases he : p = 0
  · subst p
    rw [if_pos rfl,sub_zero,sub_zero]
    have hc := closed_face x a z (β:=(r-π)/2) (γ:=q/2) (by linarith) (by linarith) (by linarith)
    rw [three,show 2*(q/2-(r-π)/2)=π-(r-q) by ring,sin_pi_sub,mul_zero,
      show 2*((r-π)/2)=r-π by ring,sin_sub_pi,show 2*(q/2)=q by ring,
      show π+(r-π)=r by ring] at hc
    linarith
  · rw [if_neg he,sub_zero]
    exact test_qualified x a z p q r hp hpq hqr hr hu hv hw

lemma reward_shift (x a : ι → ℝ) (z : Vec 2) (u : ℝ) :
    reward (fun i => unshift false u (x i)) a (turn false u z) = reward x a z := by
  have hg (l m) : K (unshift false u l) (unshift false u m) = K l m := by
    simpa [shift,unshift] using
      (shift_ker false u (unshift false u l) (unshift false u m)).2.1.symm
  simp only [reward,gram,turn_sq,hg]

theorem balanced (x μ a : ι → ℝ) (z : Vec 2) (j : ι) (hp : ∀ i,0 ≤ μ i)
    (hb : Balanced x μ) :
    μ j*reward x a z ≤ ∑ i, μ i * test x a z (x i) (x j) := by
  classical
  let u := x j
  have hex (i : ι) : ∃ v : ℝ, v ∈ Set.Ico 0 (2*π) ∧
      cos v = cos (x i-u) ∧ sin v = sin (x i-u) ∧ (i = j → v = 0) := by
    by_cases he : i = j
    · subst i; exact ⟨0,⟨le_rfl,by positivity⟩,by simp [u],by simp [u],fun _ => rfl⟩
    obtain ⟨n,h,_⟩ := existsUnique_sub_zsmul_mem_Ico (by positivity : 0 < 2*π) (x i-u) 0
    simp only [zero_add,zsmul_eq_mul] at h
    exact ⟨_,h,cos_sub_int_mul_two_pi _ _,sin_sub_int_mul_two_pi _ _,fun hij => (he hij).elim⟩
  choose v hv hc hs hj using hex
  have hvb : Balanced v μ := by
    simp only [PlanarStar.Balanced,hc,hs]
    exact hb.translate u
  let y := fun i => unshift false u (x i)
  let t := turn false u z
  have ht := (qualified y a t).weighted v μ hp hv hvb
  have he (i) : test y a t (v i) 0 = test x a z (x i) u := by
    rw [test_rep y a t (hc i) (hs i) (rfl : cos 0=cos 0) rfl]
    unfold y t
    rw [test_shift]
    simp [shift]
  have hre : reward y a t = reward x a z := reward_shift x a z u
  simp only [he,hre,mul_sub,sum_sub_distrib] at ht
  refine le_trans ?_ (sub_nonneg.mp ht)
  have hn (i : ι) (_ : i ∈ univ) : 0 ≤ μ i*(if v i = 0 then reward x a z else 0) :=
    mul_nonneg (hp i) (ite_nonneg (reward_ok x a z) le_rfl)
  simpa only [if_pos (hj j rfl)] using single_le_sum hn (mem_univ j)
end PolygonStar.Contact
