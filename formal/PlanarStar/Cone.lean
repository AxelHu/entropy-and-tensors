import PlanarStar.Arc

/-! A direct conic support reduction: two balance equations and the
quantity to be tested are the only three coordinates to preserve. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 680000

lemma relation (s : Finset ℝ) (v : ℝ → Vec 3) (hs : 3 < s.card) :
    ∃ e : ℝ → ℝ, (∑ i ∈ s, e i • v i) = 0 ∧ ∃ i ∈ s, 0 < e i := by
  have h : ¬LinearIndependent ℝ (fun i : ↥s => v i) := by
    intro hh
    have h₁ := hh.fintype_card_le_finrank
    rw [Fintype.card_coe,Module.finrank_pi,Fintype.card_fin] at h₁
    omega
  obtain ⟨d,hz,i,hn⟩ := Fintype.not_linearIndependent_iff.mp h
  let e (x : ℝ) := if h : x ∈ s then d i*d ⟨x,h⟩ else 0
  refine ⟨e,?_,i,i.2,by simpa [e,i.2,sq] using sq_pos_of_ne_zero hn⟩
  rw [← sum_attach,attach_eq_univ]
  simpa only [e,dif_pos (Subtype.property _),smul_sum,smul_smul,smul_zero] using
    congrArg (fun t : Vec 3 => d i • t) hz

lemma cone_trim (s : Finset ℝ) (v : ℝ → Vec 3) (w : ℝ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ w i) (hs : 3 < s.card) :
    ∃ t ⊂ s, ∃ q : ℝ → ℝ, (∀ i ∈ t, 0 ≤ q i) ∧
      (∑ i ∈ t, q i • v i) = ∑ i ∈ s, w i • v i := by
  obtain ⟨e,he,i,hi,hi'⟩ := relation s v hs
  let d := s.filter (fun j => 0 < e j)
  obtain ⟨j,hj,hm⟩ := exists_min_image d (fun k => w k/e k)
    ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  let p := w j / e j
  have hp' : 0 ≤ p := div_nonneg (hp j hj) hj'.le
  let q (k) := w k - p * e k
  refine ⟨s.erase j,erase_ssubset hj,q,?_,?_⟩
  · intro k hk
    have hk' := (mem_erase.mp hk).2
    apply sub_nonneg.mpr
    rcases lt_or_ge 0 (e k) with hh|hh
    · exact (le_div_iff₀ hh).mp (hm k (mem_filter.mpr ⟨hk',hh⟩))
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp' hh) (hp k hk')
  have hz : q j = 0 := by simp [q,p,div_mul_cancel₀ _ hj'.ne']
  have hm' := sum_erase_add _ (fun k => q k • v k) hj
  simp only [hz,zero_smul,add_zero] at hm'
  rw [hm']
  simp only [q,sub_smul,mul_smul,sum_sub_distrib,← smul_sum,he,smul_zero,sub_zero]

lemma Qualified.on_angles {f : ℝ → ℝ} (hf : Qualified f) (s : Finset ℝ) (w : ℝ → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ w i) (hr : ∀ i ∈ s, i ∈ Set.Ico 0 (2*π))
    (hx : ∑ i ∈ s, w i*cos i = 0) (hy : ∑ i ∈ s, w i*sin i = 0) :
    0 ≤ ∑ i ∈ s, w i*f i := by
  induction s using Finset.strongInductionOn generalizing w with
  | _ s ih =>
    rcases le_or_gt s.card 3 with hs|hs
    · let t := s.filter (fun i => 0 < w i)
      have he (g : ℝ → ℝ) : (∑ i ∈ t, w i*g i) = ∑ i ∈ s, w i*g i := by
        apply sum_subset (filter_subset _ _)
        intro i hi h
        have hz : w i = 0 := le_antisymm
          (not_lt.mp (fun h' => h (mem_filter.mpr ⟨hi,h'⟩))) (hp i hi)
        rw [hz,zero_mul]
      rw [← he f]
      exact hf.small t w (fun _ h => (mem_filter.mp h).2)
        (fun j h => hr j (mem_filter.mp h).1)
        ((he cos).trans hx) ((he sin).trans hy) ((card_filter_le _ _).trans hs)
    obtain ⟨t,ht,q,hq,he⟩ := cone_trim s (fun i => ![cos i,sin i,f i]) w hp hs
    have h₁ := congrFun he 0
    have h₂ := congrFun he 1
    have h₃ := congrFun he 2
    simp [sum_apply,hx,hy] at h₁ h₂ h₃
    rw [← h₃]
    exact ih t ht q hq (fun j hj => hr j (ht.1 hj)) h₁ h₂

end PlanarStar
