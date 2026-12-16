import RotationClouds.Freeness
import RotationClouds.Cover

/-! Greedy separated sets and copies of the attractor through marked points. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {K : Set Space} {t r : ℝ}

lemma separated_points {n : ℕ} (hn : n ≤ N K r) :
    ∃ f : Fin n → Space, (∀ i, f i ∈ K) ∧ ∀ i j, i ≠ j → r < dist (f i) (f j) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨f,hf,hp⟩ := ih ((Nat.le_succ n).trans hn)
    have h : ∃ x ∈ K, ∀ i, r < dist x (f i) := by
      by_contra! hc
      have hu := ENat.toNat_le_toNat (labels f hc) (ENat.coe_ne_top _)
      rw [Fintype.card_fin,ENat.toNat_coe] at hu
      exact (Nat.not_succ_le_self n) (hn.trans hu)
    obtain ⟨x,hx,hx'⟩ := h
    refine ⟨Fin.cons x f,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hf i
    · intro i j he
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero,Fin.cons_succ] <;> simp at he
      · apply hx'
      · rw [dist_comm]; apply hx'
      · exact hp _ _ he

lemma copy_through (hf : Fixed (F t) K) (n : ℕ) {x : Space} (hx : x ∈ K) :
    ∃ w : List Letter, w.length = n ∧ ∃ y ∈ K, word t w y = x := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨i,y,hy,rfl⟩ := hf.peel hx
    obtain ⟨w,hw,z,hz,rfl⟩ := ih hy
    exact ⟨i::w,by simp [hw],z,hz,rfl⟩

lemma scaled_selection (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) (hr : 0 < r) (hr' : r < 1) :
    let a := t*r/8
    ∃ g : Fin (N K r) → Space → Space,
      (∀ i, Set.MapsTo (g i) K K) ∧ (∀ i x y, a * dist x y ≤ dist (g i x) (g i y)) ∧
      ∀ i j, i ≠ j → ∀ x ∈ K, ∀ y ∈ K, 2*a < dist (g i x) (g j y) := by
  obtain ⟨f,hf',hp⟩ := separated_points (le_refl (N K r))
  have hc := crossed h h' (by linarith : 0 < r/8)
  let n := Nat.find hc
  have hu : t^n ≤ r/8 := Nat.find_spec hc
  have hn : 0 < n := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hu
    linarith
  have hl : t*r/8 < t^n := by
    have he : r/8 < t^(n-1) := lt_of_not_ge (Nat.find_min hc (by change n-1<n;omega))
    have hd : t^(n-1)*t = t^n := by rw [←pow_succ,Nat.sub_add_cancel hn]
    linarith [mul_lt_mul_of_pos_right he h]
  choose w hw z hz he using fun i => copy_through hf n (hf' i)
  refine ⟨fun i => word t (w i),fun i _ hx => hf.word_in _ hx,?_,?_⟩
  · intro i x y
    rw [word_dist h,hw]
    exact mul_le_mul_of_nonneg_right hl.le dist_nonneg
  · have near : ∀ i y, y ∈ K → dist (word t (w i) y) (f i) ≤ r/4 := by
      intro i y hy
      rw [←he,word_dist h,hw]
      have hb' := (dist_triangle_right y (z i) 0).trans
        (add_le_add (mem_closedBall.mp (hb hy)) (mem_closedBall.mp (hb (hz i))))
      linarith [mul_le_mul_of_nonneg_left hb' (pow_pos h n).le]
    intro i j hij x hx y hy
    have h1 := dist_triangle_left (f i) (f j) (word t (w i) x)
    have h2 := dist_triangle_right (word t (w i) x) (f j) (word t (w j) y)
    rw [dist_comm (f j)] at h2
    linarith [near i x hx,near j y hy,hp i j hij]

end RotationClouds
