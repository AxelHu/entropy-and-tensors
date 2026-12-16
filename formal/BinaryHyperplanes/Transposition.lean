import BinaryHyperplanes.Permutations

/-! The second moment of singular pencils in diagonal coordinates. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module
variable {W : Type*} [AddCommGroup W] [Module K W]
  [Fintype (Dual K W)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ι → W}

def data (i j : ι) (k : ι) : K := if k = i ∨ k = j then 0 else 1

omit [Fintype (Dual K W)] in
theorem special (i j : ι) (c : Dual K W) (h : term w i j (Equiv.swap i j) c ≠ 0) :
    ∀ k, c (w k k) = data i j k := by
  have hp := (mul_ne_zero_iff.mp h)
  obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hp.1
  intro k
  by_cases e : k = i
  · subst k
    rw [data,if_pos (Or.inl rfl)]
    exact (bit _).resolve_right (fun u => hi (by rw [u,twice]))
  by_cases a : k = j
  · subst k
    rw [data,if_pos (Or.inr rfl)]
    exact (bit _).resolve_right (fun u => hj (by rw [u,twice]))
  rw [data,if_neg (not_or.mpr ⟨e,a⟩)]
  exact (bit _).resolve_left fun u => hp.2
    (prod_eq_zero (mem_univ k) (by rw [Equiv.swap_apply_of_ne_of_ne e a,u]))

omit [Fintype (Dual K W)] in
theorem evaluate (symm : ∀ i j, w i j = w j i) {i j : ι} (hij : i ≠ j)
    (c : Dual K W) (h : ∀ k, c (w k k) = data i j k) :
    term w i j (Equiv.swap i j) c = c (w i j) := by
  let f := fun k => c (w (Equiv.swap i j k) k)
  have hi : c (w i i) = 0 := by simp [h,data]
  have hj : c (w j j) = 0 := by simp [h,data]
  have more : ∏ k ∈ (univ.erase i).erase j, f k = 1 := by
    apply prod_eq_one
    intro k hk
    obtain ⟨a,b⟩ := mem_erase.mp hk
    have e := (mem_erase.mp b).1
    simp only [f,Equiv.swap_apply_of_ne_of_ne e a,h,data,if_neg (not_or.mpr ⟨e,a⟩)]
  unfold term
  rw [hi,hj,add_zero,one_mul,one_mul]
  rw [← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ f
    (mem_erase.mpr ⟨hij.symm,mem_univ j⟩),more,mul_one]
  simp only [f,Equiv.swap_apply_left,Equiv.swap_apply_right,symm j i,selfmul]

theorem moment (symm : ∀ i j, w i j = w j i) (dim : finrank K W = Fintype.card ι + 1)
    (z : Dual K W) (nz : z ≠ 0)
    (diag : ∀ i, z (w i i) = 0)
    (uniq : ∀ c : Dual K W, (∀ i, c (w i i) = 0) → c = 0 ∨ c = z)
    (onto : ∀ a : ι → K, ∃ c : Dual K W, ∀ i, c (w i i) = a i)
    (i j : ι) :
    (∑ c : Dual K W, ((1+c (w i i))*(1+c (w j j))) * (pencil w c).det) =
      z (w i j) := by
  rw [reduce symm dim]
  by_cases e : i = j
  · subst j
    rw [fixed w (Or.inl (Equiv.swap_apply_left i i)),diag]
  classical
  obtain ⟨d,hd⟩ := onto (data i j)
  have hd' (k : ι) : (d+z) (w k k) = data i j k := by simp [hd,diag]
  have neq : d ≠ d+z := fun q => nz (add_left_cancel (q.symm.trans (add_zero _).symm))
  let f := term w i j (Equiv.swap i j)
  have he : ∑ c, f c = ∑ c ∈ ({d,d+z} : Finset (Dual K W)), f c := by
    apply Eq.symm
    apply sum_subset (subset_univ _)
    intro c _ h
    by_contra ne
    have hg := special i j c ne
    have hu (k : ι) : (c-d) (w k k) = 0 := by rw [LinearMap.sub_apply,hg,hd,sub_self]
    rcases uniq (c-d) hu with h₀|h₁
    · exact h (by simp [sub_eq_zero.mp h₀])
    · have ec : c = d+z := (sub_eq_iff_eq_add.mp h₁).trans (add_comm z d)
      exact h (by simp [ec])
  rw [he,sum_pair neq]
  unfold f
  rw [evaluate symm e d hd,evaluate symm e _ hd',LinearMap.add_apply,← add_assoc,twice,zero_add]
end BinaryHyperplanes
