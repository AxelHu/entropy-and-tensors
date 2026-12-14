import ReplicaBounds.Rank

/-!
The explicit family on 2r²+r−1 sites: integer balance on the listed
one-, two-, three- and four-bit forms forces the signed trade to
have more than 2r rows as soon as it detects the quadratic phase.
-/
namespace ReplicaBounds
open Finset
namespace Trade

variable {I K : Type*} [Fintype I]

def d (x y : I → Bit) : Bit := ∑ i, x i * y i

def digit (x : Bit) : ZMod 4 := if x = 0 then 0 else 1

def dbl (x : Bit) : ZMod 4 := 2 * digit x
def wt (s : I → ZMod 4) (x : I → Bit) := ∑ i, s i * digit (x i)

theorem dbl_inj : ∀ x y : Bit, dbl x = dbl y → x = y := by decide
theorem dbl_zero : dbl 0 = 0 := by decide

theorem d_symm (x y : I → Bit) : d x y = d y x := by simp [d,mul_comm]
theorem d_add (x y z : I → Bit) : d x (y+z) = d x y + d x z := by
  simp [d,mul_add,sum_add_distrib]

variable (s : I → ZMod 4) (sg : ∀ i, s i = 1 ∨ s i = -1)
include sg

theorem wt_add (x y : I → Bit) :
    wt s (x+y) = wt s x + wt s y + dbl (d x y) := by
  let l : Bit →+ ZMod 4 := ⟨⟨dbl,dbl_zero⟩,by decide⟩
  have h : ∀ u : ZMod 4, u = 1 ∨ u = -1 → ∀ a b : Bit,
          u * digit (a+b) = u*digit a + u*digit b + dbl (a*b) := by decide
  have eq : dbl (d x y) = ∑ i, dbl (x i * y i) := map_sum l _ _
  rw [eq]
  unfold wt
  simp_rw [Pi.add_apply, fun i => h (s i) (sg i) (x i) (y i),sum_add_distrib]

theorem orth (x y : I → Bit) (a : wt s x = 0) (b : wt s y = 0)
    (c : wt s (x+y) = 0) : d x y = 0 := by
  apply dbl_inj
  rw [wt_add s sg, a,b,zero_add,zero_add] at c
  rwa [dbl_zero]

theorem hard [Fintype K] [Nonempty I] (a b : K → I → Bit)
    (u v j : K) (diff : u ≠ v)
    (A : ∀ i, wt s (a i) = 0)
    (AB : ∀ i k, wt s (a i+b k) = 0)
    (T : ∀ i k, i ≠ k → wt s (a i+(a k+b j)) = 0)
    (U : ∀ k, wt s (a u+(a v+b k)) = 0)
    (V : ∀ l k, l ≠ k → wt s ((a u+b l)+(a v+b k)) = 0)
    (phase : d (a u) (a v) = 1) :
    2 * Fintype.card K < Fintype.card I := by
  have cancel : ∀ x y : Bit, x+y=0 → x=y := by decide
  have ab (i k : K) : d (a i) (b k) = 1 := by
    have p := orth s sg _ _ (A u) (AB v k) (U k)
    rw [d_add,phase] at p
    have e := AB i k
    have f := AB u k
    rw [wt_add s sg,A,zero_add] at e f
    have eq := add_left_cancel (e.trans f.symm)
    exact (dbl_inj _ _ eq).trans (cancel _ _ p).symm
  have aa (i k : K) (ik : i ≠ k) : d (a i) (a k) = 1 := by
    have p := orth s sg _ _ (A i) (AB k j) (T i k ik)
    rw [d_add,ab] at p
    exact cancel _ _ p
  have bb (l k : K) (lk : l ≠ k) : d (b l) (b k) = 1 := by
    have p := orth s sg _ _ (AB u l) (AB v k) (V l k lk)
    rw [d_add, d_symm _ (a v), d_symm _ (b k),d_add,d_add,aa v u diff.symm,ab,
      d_symm (b k) (a u),ab,d_symm (b k) (b l)] at p
    exact (by decide : ∀ x : Bit, 1+1+(1+x)=0 → x=1) _ p
  have even (x : I → Bit) (hx : wt s x = 0) : ∑ i, x i = 0 := by
    have self := orth s sg x x hx hx (by
      have : x+x=0 := funext fun i => (by decide : ∀ a : Bit, a+a=0) (x i)
      rw [this]; simp [wt,digit])
    simpa [d,show ∀ y : Bit, y*y=y from by decide] using self
  let X (i : I) (k : K ⊕ K) := Sum.elim (fun j => a j i) (fun j => b j i) k
  have co : (Fintype.card (K ⊕ K) : Bit) = 0 := by
    rw [Fintype.card_sum,Nat.cast_add]
    apply (by decide : ∀ x : Bit, x+x=0)
  have bound := parity_rank X co (by
    rintro (k|k)
    · exact even _ (A k)
    · have z := even _ (AB u k)
      simpa [Pi.add_apply,sum_add_distrib,even _ (A u),X] using z) (by
    rintro (k|k) (l|l) ne
    · exact aa k l (fun e => ne (congrArg Sum.inl e))
    · exact ab k l
    · exact (d_symm _ _).trans (ab l k)
    · exact bb k l (fun e => ne (congrArg Sum.inr e)))
  simpa [Fintype.card_sum,two_mul] using bound

end Trade
end ReplicaBounds
