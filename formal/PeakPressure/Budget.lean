import PeakPressure.Piece

/-! A projection cover estimate at depth D−A gives the cost of a whole cylinder. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def profile (K : Set (ℝ × ℝ)) (d C : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → ∃ F : Finset ℝ, (F.card:ℝ) ≤ C * dy (d*e) ∧
    ∀ p ∈ K, ∃ x ∈ F, |p.1-x| ≤ dy (-e)/2

namespace Family
variable {L : Family ι} {K : Set (ℝ × ℝ)} {s n J R U d C : ℝ} {k : ℕ}
    {w v z : List ι}

def span (L : Family ι) (K : Set (ℝ × ℝ)) (w : List ι) (p : ℝ × ℝ) : Prop :=
  ∃ q ∈ K, p = L.draw w q

theorem budget (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R)
    (hw : L.terminal s n U w) (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hk : w.length ≤ k) {P : Finset (ℝ × ℝ)} (hp : separated P n)
    (hc : ∀ p ∈ P, L.span K w p) :
    (P.card:ℝ) ≤ C * (R+(k:ℝ)*J+1) * dy (up L.A L.B s w + d * depth L.A L.B w) := by
  classical
  obtain ⟨F,hf,hg⟩ := cover _ (depth_pos L.A L.B w)
  let T : ℝ → Finset (ℝ × ℝ) := fun x => P.filter (L.column K w x)
  let b := (R+(k:ℝ)*J+1) * dy (up L.A L.B s w)
  have hp' : ∀ p ∈ P, ∃ x ∈ F, p ∈ T x := by
    intro p hm
    obtain ⟨q,hq,rfl⟩ := hc p hm
    obtain ⟨x,hx,he⟩ := hg q hq
    exact ⟨x,hx,mem_filter.mpr ⟨hm,q,hq,rfl,he⟩⟩
  have ht : ∀ x ∈ F, ((T x).card:ℝ) ≤ b := by
    intro x _
    refine piece_count r hR hw hj hJ hk ?_ x ?_
    · intro p hm q hq
      exact hp p (mem_filter.mp hm).1 q (mem_filter.mp hq).1
    · intro p hm
      exact (mem_filter.mp hm).2
  refine (count_cover (fun _ => b) hp' ht).trans ?_
  rw [sum_const, nsmul_eq_mul, dy_add]
  have hb : 0 ≤ b := mul_nonneg (by positivity) (dy_pos _).le
  exact (mul_le_mul_of_nonneg_right hf hb).trans (le_of_eq (by unfold b; ring))

def charge (L : Family ι) (s d : ℝ) (v z : List ι) : ℝ :=
  dy (-total (front L.A L.B s) v - total (back L.A L.B s d) z)

theorem split_budget (cover : profile K d C) (r : 0 ≤ R)
    (hR : ∀ p ∈ K, ∀ q ∈ K, |p.2-q.2| ≤ R) (c : 0 ≤ C) (hs : 0 ≤ s)
    (hw : L.terminal s n U (v++z))
    (he : peak L.A L.B (v++z) = total L.A v + total L.B z)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hk : (v++z).length ≤ k) {P : Finset (ℝ × ℝ)} (hp : separated P n)
    (hc : ∀ p ∈ P, L.span K (v++z) p) :
    (P.card:ℝ) ≤ C * (R+(k:ℝ)*J+1) * dy (s*(n+U)) * L.charge s d v z := by
  refine (budget cover r hR hw hj hJ hk hp hc).trans ?_
  rw [charge, bill L.A L.B s d he, mul_assoc (C * _), dy_scale]
  refine mul_le_mul_of_nonneg_left (dy_mono ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left hw.2 hs]

end Family

end PeakPressure
