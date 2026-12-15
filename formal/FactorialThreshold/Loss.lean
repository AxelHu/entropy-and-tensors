import FactorialThreshold.Separation

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma loss (hs : cod S = 1) (hr : uniform s r) (ha : ∀ U ∈ s, ¬U ≤ S)
    (hH : cod H = r) (hh : H ≤ S) (hp : 0 < h) :
    let p := pressure (insert H s) r (h+1)
    let p' := pressure (reduced S s) r (h+1)
    p' ≤ p ∧ (0 < meetRank S H s → p' + r.choose (h+1) ≤ p) ∧
    (¬Set.InjOn (cut S) ↑s → p' + h*r.choose (h+1) ≤ p) := by
  let t := insert H s
  let t' := reduced S s
  let d := meetRank S H s
  let C := r.choose (h+1)
  have ht : uniform t r := by
    intro U hU
    rcases mem_insert.mp hU with rfl|hU
    · exact hH
    exact hr U hU
  have ht' : uniform t' r := uniform_cut hr (fun A a => projects hs (ha A a))
  have hd : d < r := meet_lt hs hh hH s
  have h1 := pressure_eq ht h
  have h2 := pressure_eq ht' h
  have h3 : (width t + d) * C = (width t' + r)*C :=
    congrArg (· * C) (meet_width hh hH s)
  have h4 : r*(volume t' (h+1) + C) ≤ r*(volume t (h+1) + d.choose (h+1)) :=
    Nat.mul_le_mul_left _ (meet_price (fun A a => projects hs (ha A a)) hH h)
  change _ + _ * C = _ at h1 h2
  change pressure t' r (h+1) ≤ pressure t r (h+1) ∧
      (0 < d → pressure t' r (h+1) + C ≤ pressure t r (h+1)) ∧
      (¬Set.InjOn (cut S) ↑s → pressure t' r (h+1) + h*C ≤ pressure t r (h+1))
  refine ⟨?_,?_,?_⟩
  · have h5 : r*d.choose (h+1) ≤ d*C := loose_gap hd.le h
    nlinarith only [h1,h2,h3,h4,h5]
  · intro hpos
    have h5 : r*d.choose (h+1)+C ≤ d*C := step_gap hd hpos hp
    nlinarith only [h1,h2,h3,h4,h5]
  · intro hno
    by_cases hlo : h ≤ d
    · have h5 : r*d.choose (h+1)+h*C ≤ d*C := full_gap hd hlo
      nlinarith only [h1,h2,h3,h4,h5]
    have h5 : r*(volume t' (h+1) + C + (r-1).choose h) ≤ r*volume t (h+1) :=
      Nat.mul_le_mul_left _ (short_collision hs hr ha hH hno (lt_of_not_ge hlo))
    have h6 : r*(r-1).choose h = C*(h+1) := by
      have e : r = (r-1)+1 := by omega
      unfold C
      calc
        _ = ((r-1)+1)*(r-1).choose h := congrArg (· * (r-1).choose h) e
        _ = _ := by rw [Nat.add_one_mul_choose_eq,Nat.sub_add_cancel (show 1 ≤ r by omega)]
    nlinarith only [h1,h2,h3,h5,h6,Nat.zero_le (d*C),Nat.zero_le C]


end FactorialThreshold
end
