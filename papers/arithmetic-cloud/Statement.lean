import ArithmeticCloud

/-!
Independent interface to the arithmetic lemma. All distances below are
in the diagonal form (3,5,15). A length-n product is 6^n times an isometry.
The two tests use a squared-radius cutoff B/r.
-/

namespace MatrixCaps

abbrev V := ℤ × ℤ × ℤ

def step (a : Bool) (v : V) : V :=
  let (x,y,z) := v
  let s : ℤ := if a then -1 else 1
  (-4*x+10*z,3*s*x+3*y+6*s*z,-x+3*s*y-2*z)

def D (x y : V) : ℤ := 3*(x.1-y.1)^2+5*(x.2.1-y.2.1)^2+15*(x.2.2-y.2.2)^2

def motion (x : V) (q : List Bool × List Bool) :=
  D (q.1.foldr step x) (q.2.foldr step x)

def frobenius (q : List Bool × List Bool) :=
  5*motion (1,0,0) q + 3*motion (0,1,0) q + motion (0,0,1) q

theorem coordinate_test (w : List Bool) (x y : V) :
    D (w.foldr step x) (w.foldr step y) = 36^w.length * D x y :=
  ArithmeticCloud.rotation_isometry w x y

theorem cap_estimates :
    ∃ c : ℕ → ℕ, (∀ k : ℕ, 0 < k → ∃ K : ℕ, ∀ n : ℕ, (c n)^k ≤ K*16^n) ∧
      ∀ n r B : ℕ, 0 < r → ∀ S : Finset (List Bool), (∀ w ∈ S, w.length = n) →
        (((S ×ˢ S).filter fun p => motion (1,0,0) p * r ≤ (B:ℤ)*36^n).card +
         ((S ×ˢ S).filter fun p => frobenius p * r ≤ 120*(B:ℤ)*36^n).card)*r ≤
          c n*(r*2^n+B*4^n) :=
  ArithmeticCloud.uniform_price

def balanced (n : ℕ) :=
  ((Finset.univ : Finset (Fin n)).powersetCard (n/2)).image
    (fun s => List.ofFn fun i => decide (i ∈ s))

theorem volume (n : ℕ) (hn : 4 ≤ n) :
    2^(2*n) ≤ n*(balanced (2*n)).card ∧ ∀ w ∈ balanced (2*n), w.length = 2*n :=
  ⟨ArithmeticCloud.balanced_lower n hn, ArithmeticCloud.balanced_len (2*n)⟩

#print axioms coordinate_test
#print axioms cap_estimates
#print axioms volume

end MatrixCaps
