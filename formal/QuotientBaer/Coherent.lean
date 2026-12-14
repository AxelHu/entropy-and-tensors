import QuotientBaer.Masks

/-! A countable lifting recursion over a directed Luzin gap. The two
sides multiply into the direct sum, not merely its double annihilator. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)}


namespace Clash
open Filter Classical
variable {H : Ideal R} {X Y : Set R} {x y : R} {e : ℕ → R}


def left (a : Gap.S) (i : ℕ) := Gap.A a (Nat.unpair i).1 (Nat.unpair i).2
def right (a : Gap.S) (i : ℕ) := Gap.B a (Nat.unpair i).1 (Nat.unpair i).2

lemma finite_meet (a b : Gap.S) :
    ∃ s : Finset ℕ, ∀ i, left a i → right b i → i ∈ s := by
  obtain ⟨N,u⟩ := eventually_atTop.mp (Gap.thin a b)
  refine ⟨(Finset.range N).image (fun n => Nat.pair n (Gap.height b n)),fun i h g => ?_⟩
  refine Finset.mem_image.mpr ⟨(Nat.unpair i).1,Finset.mem_range.mpr
    (lt_of_not_ge fun t => u _ t _ h g),?_⟩
  change Gap.height b (Nat.unpair i).1 = (Nat.unpair i).2 at g
  rw [g,Nat.pair_unpair]

lemma sparseL (a b : Gap.S) (z : Mark e (right b) y) : Sparse e (left a) y := by
  obtain ⟨s,g⟩ := finite_meet a b
  exact ⟨s,fun i f t => by rw [z,if_neg (fun r => t (g i f r))]⟩

lemma sparseR (a b : Gap.S) (z : Mark e (left a) x) : Sparse e (right b) x := by
  obtain ⟨s,g⟩ := finite_meet a b
  exact ⟨s,fun i f t => by rw [z,if_neg (fun r => t (g i r f))]⟩

structure Pattern (e : ℕ → R) (a : Gap.S) where
  x : R
  y : R
  l : Mark e (left a) x
  r : Mark e (right a) y

variable (b : Baer R) (p : Parcel e)
include b p in
lemma next (a : Gap.S) (w : ∀ i : Gap.S, i < a → Pattern e i) :
    ∃ v : Pattern e a, v.x*v.y ∈ base e ∧
      ∀ i h, v.x*(w i h).y ∈ base e ∧ (w i h).x*v.y ∈ base e := by
  obtain ⟨x,hx,s⟩ := extend b p (left a) (fun i : Gap.Prev a => (w i.val i.property).y)
  let old : Option (Gap.Prev a) → R
    | none => x
    | some i => (w i.val i.property).x
  obtain ⟨y,hy,t⟩ := extend b p (right a) old
  refine ⟨⟨x,y,hx,hy⟩,?_,fun i h => ⟨s ⟨i,h⟩ (sparseL a i (w i h).r),?_⟩⟩
  · change x*y ∈ _
    rw [mul_comm]
    exact t none (sparseR a a hx)
  change (w i h).x*y ∈ _
  rw [mul_comm]
  exact t (some ⟨i,h⟩) (sparseR i a (w i h).l)

def masks (b : Baer R) (p : Parcel e) : ∀ a, Pattern e a :=
  wellFounded_lt.fix (C := Pattern e) (fun a w => (next b p a w).choose)

lemma relation (a : Gap.S) :
    (masks b p a).x * (masks b p a).y ∈ base e ∧
    ∀ i : Gap.S, i < a → (masks b p a).x*(masks b p i).y ∈ base e ∧
      (masks b p i).x*(masks b p a).y ∈ base e := by
  have w := (next b p a (fun i _ => masks b p i)).choose_spec
  have z : masks b p a = (next b p a (fun i _ => masks b p i)).choose :=
    WellFounded.fix_eq _ _ _
  rw [z]
  exact w

lemma mutually (a c : Gap.S) : (masks b p a).x*(masks b p c).y ∈ base e := by
  rcases lt_trichotomy a c with u|u|u
  · exact ((relation b p c).2 a u).2
  · subst c;exact (relation b p a).1
  exact ((relation b p a).2 c u).1

end Clash
end
end QuotientBaer
