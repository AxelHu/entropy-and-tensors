import QuotientBaer.Basics

/-! Countable cofinality of principal ideals inside one ideal in a
zero-dimensional chain stalk. At each order n maximize the number
of n-nilpotent factors which can still divide a fixed nonzero element. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}

namespace Steps
open CountableCorner hiding Div
local notation "Dv" => CountableCorner.Div
variable {x y z : R}
lemma comp (hm : m.IsPrime) (h : Dv m a b) (f : Dv m x y) : Dv m (a*x) (b*y) := by
  obtain ⟨s,h,u⟩ := h
  obtain ⟨t,k,v⟩ := f
  exact ⟨s*t,hm.mul_notMem h k,by rw [mul_mul_mul_comm];exact mul_dvd_mul u v⟩

lemma here (hm : m.IsPrime) (x : R) : Dv m x x := ⟨1,hm.one_notMem,by rw [one_mul]⟩

lemma pow (hm : m.IsPrime) (h : Dv m a b) (n : ℕ) : Dv m (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact here hm _
  | succ n ih => rw [pow_succ,pow_succ];exact comp hm ih h

lemma kill (hm : m.IsPrime) (h : GermZero m a) (f : Dv m a b) : GermZero m b := by
  obtain ⟨s,ns,hs⟩ := h
  obtain ⟨t,nt,c,hc⟩ := f
  exact ⟨s*t,hm.mul_notMem ns nt,by rw [mul_assoc,hc,←mul_assoc,hs,zero_mul]⟩

def Reach (m I : Ideal R) (x : R) (n k : ℕ) : Prop :=
  ∃ z ∈ I, ∃ a : R, GermZero m (a^n) ∧ Dv m (a^k*z) x

lemma last (hm : m.IsPrime) (l : ChainAt m) (hx : x ∈ I) (nx : ¬GermZero m x) (n : ℕ) :
    ∃ z ∈ I, ∀ w ∈ I, ∀ b : R, GermZero m (b^(n+1)) → ¬Dv m (b*w) z := by
  classical
  let k := Nat.findGreatest (Reach m I x (n+1)) (n+1)
  have t : Reach m I x (n+1) 0 := ⟨x,hx,0,
    ⟨1,hm.one_notMem,by simp⟩,by simp only [pow_zero,one_mul];exact here hm x⟩
  obtain ⟨z,hz,a,ha,u⟩ := Nat.findGreatest_spec (Nat.zero_le _) t
  have s : k < n+1 := by
    apply lt_of_le_of_ne (Nat.findGreatest_le _)
    intro p
    apply nx
    change Dv m (a^k*z) x at u
    change k = n+1 at p
    rw [p] at u
    exact kill hm ha (local_trans hm (show Dv m (a^(n+1)) (a^(n+1)*z) from
      ⟨1,hm.one_notMem,by rw [one_mul];exact dvd_mul_right _ _⟩) u)
  refine ⟨z,hz,?_⟩
  intro w hw b hb v
  have g := local_trans hm (comp hm (here hm (a^k)) v) u
  have fail : ¬Reach m I x (n+1) (k+1) := Nat.findGreatest_is_greatest
    (Nat.lt_succ_self k) s
  apply fail
  rcases l a b with q|q
  · refine ⟨w,hw,a,ha,?_⟩
    rw [pow_succ,mul_assoc]
    exact local_trans hm (comp hm (here hm _) (comp hm q (here hm _))) g
  refine ⟨w,hw,b,hb,?_⟩
  rw [pow_succ,mul_assoc]
  exact local_trans hm (comp hm (pow hm q _) (here hm _)) g

lemma cofinal (hm : m.IsPrime) (l : ChainAt m) (d : RegularPowers R) (I : Ideal R) :
    ∃ y : ℕ → R, (∀ i, y i ∈ I) ∧ ∀ w ∈ I, ∃ n, Dv m (y n) w := by
  by_cases p : ∃ x ∈ I, ∀ w ∈ I, Dv m x w
  · obtain ⟨x,hx,v⟩ := p
    exact ⟨fun _ => x,fun _ => hx,fun w hw => ⟨0,v _ hw⟩⟩
  push Not at p
  obtain ⟨x,hx,nx⟩ := p 0 I.zero_mem
  have nz : ¬GermZero m x := by
    rintro ⟨s,ns,h⟩
    exact nx ⟨s,ns,by rw [h]⟩
  choose y h f using fun n => last hm l hx nz n
  refine ⟨y,h,?_⟩
  intro z hz
  by_contra c
  push Not at c
  obtain ⟨w,hw,t⟩ := p z hz
  obtain ⟨s,ns,b,e⟩ := (l z w).resolve_left t
  have bm : b ∈ m := by
    by_contra g
    exact t ⟨b,g,s,by rw [mul_comm,←e,mul_comm]⟩
  obtain ⟨r,u,n,j⟩ := kill_pow d hm bm
  have a : GermZero m (b^(n+1)) := ⟨r,u.1,by rw [pow_succ,←mul_assoc,j,zero_mul]⟩
  have q : Dv m (b*w) z := ⟨s,ns,by rw [e,mul_comm w b]⟩
  exact f n w hw b a (local_trans hm q ((l (y n) z).resolve_left (c n)))

end Steps
end
end QuotientBaer
