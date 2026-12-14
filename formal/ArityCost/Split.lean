import ArityCost.Package

/-! Separate the diagonal on the spare slots from the sieved product
on the observed slots. This is an integer identity, before reduction. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

def stem (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p)
    (s : Slots m) (j : Fin n) : ℤ :=
  if s ∈ S then h.primeRow p (x s) j else if j = i then 1 else 0

def tooth (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p)
    (r : Rows m n) (s : Slots m) : ℤ :=
  if s ∈ S then 1 else ((x s).2 i r).val

def front (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p) : ℤ :=
  value (marked i) (h.stem i S x)

def back (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p) : ℤ :=
  ∑ r : Rows m n, ∏ s, h.tooth i S x r s

theorem factor (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p) :
    h.diag p i S x = ((h.front i S x * h.back i S x : ℤ) : Cyc p (level b m i)) := by
  have a (r : Rows m n) (s : Slots m) (j : Fin n) :
      (h.choosePort p i S r s).read (x s) j = h.stem i S x s j * h.tooth i S x r s := by
    by_cases g : s ∈ S
    · simp [choosePort,stem,tooth,g,active]
    by_cases k : j = i <;> simp [choosePort,stem,tooth,g,extra,k]
  rw [diag,MultilinearMap.sum_apply,back,Finset.mul_sum,Int.cast_sum]
  refine sum_congr rfl fun r _ => ?_
  change (value (marked i) (fun s => (h.choosePort p i S r s).read (x s)) :
    Cyc p (level b m i)) = _
  congr 1
  simp only [front,value,a,prod_mul_distrib,sum_mul,mul_assoc]

theorem front_small (hp : p.Prime) (i : Fin n) (S : Finset (Slots m))
    (x : Slots m → h.space p) (sz : S.card = m)
    (bad : ∀ s ∈ S, ¬dv p (row m i) (∑ j, h.primeRow p (x s) j)) :
    ¬dv p (m*row m i) (h.front i S x) := by
  have hs : 0 < S.card := by rw [sz];exact h.pos
  have e : m*row m i = S.card*row m i := by rw [sz]
  rw [e,front]
  apply visible hp _ _ S (h.row_pos i) hs
  · intro s j e
    rw [sz,stem]
    split
    · exact h.deep i j (h.active i p) e _
    have ne : j ≠ i := (mem_Iio.mp e).ne
    rw [if_neg ne]
    exact dv.zero _ _
  · intro s e;simpa [stem,e] using bad s e
  intro s e
  simpa [stem,e,dv] using (show ¬(p:ℤ) ∣ 1 from by exact_mod_cast hp.not_dvd_one)

end Scale

end
end ArityCost
