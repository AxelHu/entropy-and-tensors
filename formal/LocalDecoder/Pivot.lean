import LocalDecoder.Edge

/-! Valuation pivot in a family of separated height tests. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

structure Stair (C : Code ι) (L : ℕ) where
  test : ι → ℕ
  price : ι → ℕ
  large : ∀ i, L ≤ test i
  bounded : ∀ i, test i + price i ≤ C.N i + C.A i
  seen : ∀ i, C.A i < price i
  separate : ∀ i j, i ≠ j → test j + price j ≤ test i + price i →
    C.N j + C.A j < test i + price i
  decrease : ∀ i j, test i + price i ≤ test j + price j → C.A j ≤ C.A i

namespace Stair
variable {C : Code ι} {L : ℕ} (s : Stair C L)

def height (i : ι) := s.test i + s.price i

variable {I : Finset ι} {x : ι → ℤ}
omit [Fintype ι] in
lemma pivot (hp : p.Prime) (nr : ∀ j ∈ I, dv p L (x j) → x j = 0)
    (h : ∃ i ∈ I, ¬dv p L (x i)) :
    ∃ (i : ι) (ν : ℕ), i ∈ I ∧ C.A i ≤ ν ∧ ν < C.A i + L ∧
      (¬dv p (ν+1) ((p:ℤ)^(C.A i)*x i)) ∧
      (∀ j ∈ I, dv p ν ((p:ℤ)^(C.A j)*x j)) ∧
      (∀ j ∈ I, s.height i < s.height j → dv p (ν+1) ((p:ℤ)^(C.A j)*x j)) := by
  classical
  obtain ⟨i,hi,fx⟩ := h
  let W (j : ι) := (p:ℤ)^(C.A j)*x j
  have hL : 0 < L := Nat.pos_of_ne_zero fun z => fx (z ▸ dv.base _ _)
  have ok : ∃ n : ℕ, ∃ j ∈ I, ¬dv p (n+1) (W j) := by
    refine ⟨C.A i+L-1,i,hi,?_⟩
    unfold W
    rw [Nat.sub_add_cancel (by omega),dv.shift hp]
    exact fx
  let ν := Nat.find ok
  let S := I.filter fun j => ¬dv p (ν+1) (W j)
  have ne : S.Nonempty := by
    obtain ⟨j,a,b⟩ := Nat.find_spec ok
    exact ⟨j,mem_filter.mpr ⟨a,b⟩⟩
  obtain ⟨r,hr,mx⟩ := S.exists_max_image s.height ne
  obtain ⟨ri,rz⟩ := mem_filter.mp hr
  have vr : C.A r ≤ ν := by
    by_contra! v
    exact rz (((dv.base p (x r)).scale (C.A r)).weaken (by omega))
  have mn (j : ι) (hj : j ∈ I) : dv p ν (W j) := by
    by_cases q : ν = 0
    · rw [q]; exact dv.base _ _
    by_contra bad
    have low : ν ≤ ν-1 := Nat.find_min' ok ⟨j,hj, by rwa [Nat.sub_add_cancel (by omega)]⟩
    omega
  have strict (j : ι) (hj : j ∈ I) (gt : s.height r < s.height j) : dv p (ν+1) (W j) := by
    by_contra z
    exact gt.not_ge (mx j (mem_filter.mpr ⟨hj,z⟩))
  refine ⟨r,ν,ri,vr,?_,rz,mn,strict⟩
  by_contra! z
  have k : dv p L (x r) := (mn r ri).drop hp z
  apply rz;unfold W;rw [nr r ri k,mul_zero];exact dv.zero _ _

end Stair

end
end LocalDecoder
