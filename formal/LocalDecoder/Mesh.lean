import LocalDecoder.Scales

/-! A cyclic-target obstruction for every edge of the test graph. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {n p : ℕ} [NeZero n]

def conductor (i : Fin n) (r : ℕ) := size n (r+step i) + 2*fall i

def upCut (i : Fin n) (r : ℕ) :
    Cut (right n r) (left n (r+step i)) (conductor i r) where
  I := univ.filter fun j => i ≤ j
  deep j h := by
    rw [right_period]
    unfold conductor;rw [edge_size]
    rcases (mem_filter.mp h).2.eq_or_lt with e|z
    · rw [e]
    · have := rise_sep z;omega
  low j h := by
    have z : j < i := lt_of_not_ge fun q => h (mem_filter.mpr ⟨mem_univ _,q⟩)
    simp only [right,left,conductor]
    have := fall_sep z;omega
  enough := by simp only [right,conductor,edge_size];omega

def downCut (i : Fin n) (r : ℕ) :
    Cut (left n (r+step i)) (right n r) (conductor i r) where
  I := univ.filter fun j => j ≤ i
  deep j h := by
    rw [left_period]
    unfold conductor
    rcases (mem_filter.mp h).2.eq_or_lt with e|z
    · rw [e]
    · have := fall_sep z;omega
  low j h := by
    have z : i < j := lt_of_not_ge fun q => h (mem_filter.mpr ⟨mem_univ _,q⟩)
    simp only [right,left,conductor,edge_size]
    have := rise_step z;have := rise_min i;have := fall_max i;omega
  enough := by simp only [left,conductor];omega

variable [NeZero p]

def probe (p : ℕ) [NeZero p] (i : Fin n) (r : ℕ) :
    Bimap p (right n r) (left n (r+step i)) (conductor i r) :=
  Cut.witness p (upCut i r) (downCut i r)

theorem admissible (i : Fin n) (r : ℕ) :
    ∀ x ∈ Code.U p (right n r), ∀ y ∈ Code.U p (left n (r+step i)),
      probe p i r x y = 0 := by
  have ha : conductor i r ≤ (right n r).B + (left n (r+step i)).B := by
    simp only [right,left,conductor]
    have := fall_max i;have := rise_min i;have := rise_max i;have := size_min n r;omega
  exact fun _ hx _ hy => Cut.box p (upCut i r) (downCut i r) ha hx hy

lemma obligation (hp : p.Prime) (i : Fin n) (r : ℕ)
    {K : Label p (right n r)} {L : Label p (left n (r+step i))}
    (hK : K ≤ Code.U p (right n r)) (hL : L ≤ Code.U p (left n (r+step i)))
    (route : Serves (probe p i r) K L) :
    i ∈ (ascending n r).bill p K ∨ i ∈ (descending n (r+step i)).bill p L := by
  have he : conductor i r = size n r + rise i + fall i + (rise i + fall i) := by
    rw [conductor,edge_size];omega
  have z : size n (r+step i) - rise i = size n r + rise i := by rw [edge_size];omega
  rw [Stair.on_bill,Stair.on_bill]
  simp only [ascending,descending,z]
  exact edge hp (upCut i r) (downCut i r) route hK hL he

end
end LocalDecoder
