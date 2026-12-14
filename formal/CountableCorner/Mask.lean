import CountableCorner.Compare
import CountableCorner.Meet
import CountableCorner.Tree
import Mathlib.Data.Nat.Pairing

/-! A relation plane indexed by at most aleph one elements rules out
infinitely many maximal ideals. -/
namespace CountableCorner.Gap
open LayerCriterion Submodule Filter Classical
noncomputable section
variable {R : Type*} [CommRing R] {e : ℕ → R}

def Mask (e : ℕ → R) (f : S → ℕ → ℕ → Prop) (x : S → R) : Prop :=
  ∀ a n u, e (Nat.pair n u) * x a = if f a n u then e (Nat.pair n u) else 0

lemma cover (h : Paste R) (w : Parcel e) (f : S → ℕ → ℕ → Prop) :
    ∃ x : S → R, Mask e f x := by
  choose x k using fun a : S => h e w (fun i =>
    if f a (Nat.unpair i).1 (Nat.unpair i).2 then (1:R) else 0)
  exact ⟨x,fun a n u => by rw [k];simp⟩

lemma silent {f g : S → ℕ → ℕ → Prop} {x : S → R} (a : S) (h : Mask e g x)
    (r : R) (k : r ∈ Ideal.span (Set.range x))
    (l : ∀ b, ∀ᶠ n in atTop, ∀ u, f a n u → ¬g b n u) :
    ∀ᶠ n in atTop, ∀ u, f a n u → e (Nat.pair n u)*r=0 := by
  induction k using Submodule.span_induction with
  | mem r p =>
    obtain ⟨b,rfl⟩ := p
    exact (l b).mono fun n s u t => by rw [h,if_neg (s u t)]
  | zero => simp
  | add y z _ _ p q =>
    exact (p.and q).mono fun n i u v => by rw [mul_add,i.1 u v,i.2 u v,zero_add]
  | smul r y _ p =>
    exact p.mono fun n i u v => by rw [smul_eq_mul,mul_left_comm,i u v,mul_zero]

lemma bound {f g : S → ℕ → ℕ → Prop} {x y : S → R} {r : R}
    (p : Mask e f x) (q : Mask e g y)
    (w : ∀ a b, ∀ᶠ n in atTop, ∀ u, f a n u → ¬g b n u) (t : r ∈ bounds x y) (a : S) :
    ∀ᶠ n in atTop, ∀ u, f a n u → e (Nat.pair n u)*r=0 := by
  apply (silent a q (r*x a) (t a) (w a)).mono
  intro n hn u v
  specialize hn u v
  rwa [mul_left_comm,p,if_pos v,mul_comm] at hn

lemma non_plane (p : Paste R) (q : ∀ x y : S → R, GoodPlane (axes x y))
    (w : Parcel e) (ne : ∀ i, e i ≠ 0) : False := by
  obtain ⟨x,h⟩ := cover p w A
  obtain ⟨y,k⟩ := cover p w B
  obtain ⟨r,s,hs,l,t⟩ := compare_axes x y (q x y)
  have forward := bound h k thin l
  have reverse := bound k h (fun a b => (thin b a).mono fun n d u i j => d u j i) t
  choose f u using fun a : S => Filter.eventually_atTop.mp ((forward a).and (reverse a))
  obtain ⟨a,b,n,j,o,m,A',B'⟩ := hit f
  have g := (u a n o).1 j A'
  have z := (u b n m).2 j B'
  exact ne (Nat.pair n j) (by simpa [hs] using
    (show e (Nat.pair n j)*(r+s)=0 by rw [mul_add,g,z,zero_add]))

def Maxs (R : Type*) [CommRing R] := patchSet (fun _ : Ideal R => True) 1

lemma finite_maxs (d : RegularPowers R) (p : Paste R)
    (q : ∀ x y : S → R, GoodPlane (axes x y)) : (Maxs R).Finite := by
  by_contra h
  obtain ⟨e,w,u⟩ := disjoint _ d h
  apply non_plane p q w
  intro i l
  obtain ⟨m,_,_,n⟩ := u i
  exact n (by rw [l];exact m.zero_mem)

end
end CountableCorner.Gap
