import PeakPressure.Open
import PeakPressure.Shift
import PeakPressure.Packing

/-! A finite lower bound for the transverse branch under an interior marker. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def thin (P : Finset (ℝ × ℝ)) (e : ℝ) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, |p.1-q.1| ≤ dy (-e) → p = q

namespace Family
variable {L : Family ι} {U K : Set (ℝ × ℝ)} {H : List ι} {g J n A B : ℝ}
    {k : ℕ} {P : Finset (ℝ × ℝ)} {V : Finset (List ι)}

def send (L : Family ι) (H : List ι) (x : List ι × (ℝ × ℝ)) : ℝ × ℝ :=
  L.draw (x.1 ++ H) x.2

theorem distinguish (hu : L.closedUnder U) (hs : L.splits U)
    (hmark : L.marker K U H g) (hg : 0 < g)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (hV : ∀ w ∈ V, w.length = k ∧ total L.A w = A ∧ total L.B w = B ∧ peak L.A L.B w = B)
    (hscale : dy B * ((k:ℝ)*J+1)*dy (-n) < g)
    (hp : thin P (n-A-total L.A H)) (hK : ∀ p ∈ P, p ∈ K)
    (p : List ι × ℝ × ℝ) (h : p ∈ V ×ˢ P) (q : List ι × ℝ × ℝ) (e : q ∈ V ×ˢ P)
    (ht : dist (L.send H p) (L.send H q) ≤ dy (-n)) : p = q := by
  rcases p with ⟨w,p⟩
  rcases q with ⟨v,q⟩
  obtain ⟨hw,hp'⟩ := mem_product.mp h
  obtain ⟨hv,hq'⟩ := mem_product.mp e
  obtain ⟨hk,ha,_,hb⟩ := hV w hw
  have he : w = v := conflict hu hs hmark hg hj hJ
    (hk.trans (hV v hv).1.symm) (hK p hp') (hK q hq') (dy_pos _).le
    (by rw [hk,hb];exact hscale) ht
  subst v
  refine Prod.ext rfl ?_
  apply hp p hp' q hq'
  simp only [send,Prod.dist_eq,Real.dist_eq,max_le_iff] at ht
  rw [L.horiz_back (w++H) p q]
  refine (mul_le_mul_of_nonneg_left ht.1 (dy_pos _).le).trans ?_
  rw [dy_scale,total_app,ha]
  exact le_of_eq (by congr 1;ring)

theorem lower_count (hu : L.closedUnder U) (hs : L.splits U) (cur : L.closedUnder K)
    (hmark : L.marker K U H g) (hg : 0 < g)
    (hj : 0 ≤ J) (hJ : ∀ i, |L.c i| ≤ dy (-L.B i) * J)
    (W : Finset (List ι))
    (hW : ∀ w ∈ W, w.length = k ∧ total L.A w = A ∧ total L.B w = B)
    (hslow : A ≤ B) (hscale : dy B * ((k:ℝ)*J+1)*dy (-n) < g)
    (hp : thin P (n-A-total L.A H)) (hK : ∀ p ∈ P, p ∈ K) :
    ∃ Q : Finset (ℝ × ℝ), separated Q n ∧ (∀ q ∈ Q, q ∈ K) ∧
      W.card * P.card ≤ Q.card * (k+1) := by
  classical
  obtain ⟨V,hv,hV⟩ := rotate L.A L.B W hW
  rw [max_eq_left hslow] at hV
  have ht := distinguish hu hs hmark hg hj hJ hV hscale hp hK
  refine ⟨(V ×ˢ P).image (L.send H),?_,?_,?_⟩
  · intro p e q f hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp e
    obtain ⟨b,hb,rfl⟩ := mem_image.mp f
    exact congrArg (L.send H) (ht a ha b hb
      (by rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq];exact max_le hx hy))
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    exact inside cur _ (hK _ (mem_product.mp ha).2)
  · have he : Set.InjOn (L.send H) ↑(V ×ˢ P) :=
      fun a ha b hb e => ht a ha b hb (by rw [e, dist_self];exact (dy_pos _).le)
    rw [card_image_iff.mpr he,card_product]
    exact (Nat.mul_le_mul_right P.card hv).trans (le_of_eq (by ring))

end Family

end PeakPressure
