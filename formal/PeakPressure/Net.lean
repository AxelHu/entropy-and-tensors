import PeakPressure.Bridge

/-! One-dimensional covering and separated-set estimates, at every real scale. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable {K : Set (ℝ × ℝ)} {P Q : Finset (ℝ × ℝ)} {e R d C : ℝ}

def sample (K : Set (ℝ × ℝ)) (P : Finset (ℝ × ℝ)) (e : ℝ) : Prop :=
  thin P e ∧ ∀ p ∈ P, p ∈ K

theorem size_sample (hp : sample K P e) (hr : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) :
    (P.card : ℝ) ≤ dy e * R + 1 := by
  classical
  let swap : ℝ × ℝ → ℝ × ℝ := fun x => (0,x.1)
  have hi : Set.InjOn swap (P : Set (ℝ × ℝ)) := by
    intro p hv q hw h
    exact hp.1 p hv q hw (by simp [show p.1=q.1 from congrArg Prod.snd h,(dy_pos (-e)).le])
  rw [← card_image_of_injOn hi]
  refine count_column (n:=e) ?_ (mul_nonneg (dy_pos e).le hr) ?_
  · intro p hv q hw _ h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    rw [hp.1 x hx y hy h]
  intro p hv q hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
  exact ⟨by simpa [swap] using (dy_pos (-e)).le,
    mul_le_mul_of_nonneg_left (hR x (hp.2 x hx) y (hp.2 y hy)) (dy_pos e).le⟩

theorem max_net (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R) (e : ℝ) :
    ∃ P : Finset (ℝ × ℝ), sample K P e ∧ ∀ p ∈ K, ∃ q ∈ P, |p.1-q.1| ≤ dy (-e) := by
  classical
  by_contra! hc
  have grow (n : ℕ) : ∃ P : Finset (ℝ × ℝ), sample K P e ∧ P.card = n := by
    induction n with
    | zero => exact ⟨∅,⟨by simp [thin],by simp⟩,card_empty⟩
    | succ n ih =>
      obtain ⟨P,hP,hc'⟩ := ih
      obtain ⟨r,hr',hw⟩ := hc P hP
      have h₁ : r ∉ P := fun h => by simpa using (dy_pos (-e)).trans (hw r h)
      refine ⟨insert r P, ⟨?_,?_⟩, (card_insert_of_notMem h₁).trans (by rw [hc'])⟩
      · intro p hp q hq h
        rcases mem_insert.mp hp with rfl|hpa <;> rcases mem_insert.mp hq with rfl|hqa
        · rfl
        · exact False.elim ((hw q hqa).not_ge h)
        · exact False.elim ((hw p hpa).not_ge (by rwa [abs_sub_comm]))
        · exact hP.1 p hpa q hqa h
      intro p hp
      rcases mem_insert.mp hp with rfl|hp
      · exact hr'
      · exact hP.2 p hp
  obtain ⟨n,hn⟩ := exists_nat_gt (dy e * R + 1)
  obtain ⟨P,hP,hc'⟩ := grow n
  exact hn.not_ge (by rw [← hc'];exact size_sample hP hr hR)

theorem make_profile (hr : 0 ≤ R) (hR : ∀ p ∈ K, ∀ q ∈ K, |p.1-q.1| ≤ R)
    (h : ∀ e : ℝ, 0 ≤ e → ∀ P : Finset (ℝ × ℝ), sample K P e →
      (P.card:ℝ) ≤ C * dy (d*e)) :
    profile K d (C*dy d) := by
  classical
  intro e he
  obtain ⟨P,hP,hp⟩ := max_net hr hR (e+1)
  refine ⟨P.image Prod.fst,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ((h _ (by linarith) _ hP).trans ?_)
    rw [mul_assoc,dy_scale, show d*(e+1) = d+d*e by ring]
  intro p hm
  obtain ⟨q,hq,hh⟩ := hp p hm
  refine ⟨q.1,mem_image_of_mem _ hq,hh.trans ?_⟩
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  nth_rw 1 [show (2:ℝ) = dy 1 by simp [dy]]
  rw [dy_scale,show -(e+1)+1 = -e by ring]

end PeakPressure
