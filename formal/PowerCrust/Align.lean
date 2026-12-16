import PowerCrust.Tune

/-! Small first letters protect all three coordinates at once. -/
open Finset
namespace PowerCrust
set_option maxHeartbeats 1200000

noncomputable section

lemma align (n : ℕ) :
    ∃ (N : ℕ) (P : E → E), n ≤ N ∧ Block N P ∧
      (P 0).1 ≤ p^n * p^(3*N) ∧
      ∀ z ∈ K, dist (P z) (P 0) ≤ p^n * p^(3*N) ∨ p^(3*N) ≤ (P z).1 := by
  obtain ⟨a,b,ha,hab,hb,hgap⟩ := gap (pw (8*n+4))
  have hb0 := ha.trans hab
  have h₀ := div_pos ha hb0
  have h₁ := (div_lt_one hb0).mpr hab
  obtain ⟨c,hc,hc'⟩ := exists_between h₁
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (pw (n+1)) hc'
  obtain ⟨l,W,u,hw,hu,hu',hlo,hhi⟩ := boost a b c ha hb0 (hb.trans (pu _)) hc hc' m
  have he := hu'.trans (mul_le_mul_of_nonneg_left hb (pw _).le)
  rw [←pow_add] at he
  obtain ⟨k,hk,hs,hs'⟩ := ratio_choice hu he
  let P := run k ∘ W
  let N := l+k+1
  have hp : Block N P := hw.extend k
  have hleft (z : E) (hz : z ∈ K) (hza : Q z ≤ a) : (P z).1 ≤ p^n * p^(3*N) := by
    have hr : a/b*c^m ≤ p^(n+1) := (mul_le_of_le_one_left
      (pow_pos (h₀.trans hc) _).le h₁.le).trans hm.le
    have hx := (hlo z hz hza).trans (mul_le_mul_of_nonneg_right hr hu.le)
    dsimp only [P, Function.comp_apply]
    rw [run_X]
    calc
      _ ≤ p^(2*(k+1)) * (p^(n+1) * u) := mul_le_mul_of_nonneg_left hx (pw _).le
      _ = p^(n+1) * (p^(2*(k+1))*u) := by ring
      _ ≤ p^(n+1) * (4*p^(3*N)) := mul_le_mul_of_nonneg_left hs' (pw _).le
      _ = _ := by rw [pow_succ];unfold p;ring
  have hy (z : E) (hz : z ∈ K) : (P z).2.1 ≤ p^n * p^(3*N) := by
    rw [←pow_add]
    exact (run_Y k (hw.maps hz)).2.trans (pm (by dsimp [N];omega))
  have hz0 := hleft 0 K_start (by simpa [Q,φ] using ha.le)
  refine ⟨N,P,by dsimp [N];omega,hp,hz0,?_⟩
  intro z hz
  rcases hgap z hz with hl|hr
  · have h1 := hleft z hz hl
    have hv := K_sub (hp.maps hz)
    have ht := K_sub (hp.maps K_start)
    have hq : z.2.1 ≤ p^(8*n+4) := calc
      _ ≤ Q z := le_add_of_nonneg_left (φbounds _).1
      _ ≤ _ := hl.trans (hab.le.trans hb)
    have htag : z.2.2 ≤ p^n := (small_tag n hz hq).trans (pm (by omega))
    apply Or.inl
    rw [bound,hp.tag]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · linarith [hv.1.1]
    · linarith [ht.1.1]
    · linarith [hv.2.1.1,hy 0 K_start]
    · linarith [ht.2.1.1,hy z hz]
    · exact (neg_nonpos.mpr (mul_pos (pw _) (pw _)).le).trans
        (mul_nonneg (pw _).le (K_sub hz).2.2.1)
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right htag (pw _).le
  apply Or.inr
  dsimp only [P, Function.comp_apply]
  rw [run_X]
  exact hs.trans (mul_le_mul_of_nonneg_left (hhi z hz hr) (pw _).le)
end

end PowerCrust
