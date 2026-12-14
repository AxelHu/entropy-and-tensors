import LocalDecoder.Pivot

/-! A relation modulo the paid subgroup is shifted to a height
where only its pivot can contribute to the detected digit. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

namespace Stair

variable {C : Code ι} {L : ℕ} (s : Stair C L)

omit [Fintype ι] in
lemma read_high (hp : p.Prime) {x : ℤ} {ν k : ℕ}
    (ha : a < c) (hv : a ≤ ν) (hd : dv p ν ((p:ℤ)^a*x)) (hk : k+ν+1=t+c) :
    ∃ y : ℤ, (p:ℤ)^t*y = (p:ℤ)^k*x ∧
      (dv p c ((p:ℤ)^a*y) ↔ dv p (ν+1) ((p:ℤ)^a*x)) := by
  obtain ⟨z,rfl⟩ := (hd.drop hp (a:=ν-a) (by omega)).split
  refine ⟨(p:ℤ)^(c-1-a)*z,?_,?_⟩
  · rw [←mul_assoc,←pow_add,←mul_assoc,←pow_add,show t+(c-1-a)=k+(ν-a) by omega]
  · rw [←mul_assoc,←pow_add,←mul_assoc,←pow_add, show a+(ν-a)=ν by omega,
      show a+(c-1-a)=c-1 by omega]
    have e := dv.shift (p:=p) (n:=c-1) (a:=1) (x:=z) hp
    rw [Nat.sub_add_cancel (by omega)] at e
    exact e.trans (dv.shift (p:=p) (n:=ν) (a:=1) (x:=z) hp).symm

omit [Fintype ι] in
lemma read_low (hp : p.Prime) {x : ℤ} {ν k : ℕ}
    (hd : dv p ν ((p:ℤ)^a*x)) (hk : b+a ≤ k+ν) :
    dv p b (0-(p:ℤ)^k*x) := by
  have h := hd.scale k
  rw [mul_left_comm] at h
  exact (dv.zero _ _).sub (h.drop hp (by omega))

lemma detect (hp : p.Prime) {K : Label p C} {I : Finset ι}
    (paid : ∀ i ∈ I, Charge p C K (s.test i) (s.price i)) {x : ι → ℤ}
    (off : ∀ j ∉ I, x j = 0) (nr : ∀ j ∈ I, dv p L (x j) → x j = 0)
    (hx : project p C.N x ∈ K) : ∀ j ∈ I, dv p L (x j) := by
  classical
  by_contra! bad
  obtain ⟨i,ν,hi,av,lo,f,mn,mx⟩ := s.pivot hp nr bad
  have sa := s.seen i
  let k := s.height i - (ν+1)
  have kt : k+ν+1=s.test i + s.price i := by
    have := s.large i
    unfold k height;omega
  have d (j : ι) : ∃ y : ℤ,
      dv p (C.N j) ((p:ℤ)^(s.test i)*y - (p:ℤ)^k*x j) ∧
      (dv p (s.price i) ((p:ℤ)^(C.A j)*y) ↔ j ≠ i) := by
    by_cases hj : j ∈ I
    · by_cases high : s.height i ≤ s.height j
      · have z := s.decrease i j high
        obtain ⟨y,eq,iff⟩ := read_high hp (a:=C.A j) (c:=s.price i) (by omega)
          (by omega) (mn j hj) kt
        refine ⟨y,by rw [eq,sub_self];exact dv.zero _ _,iff.trans ⟨?_,?_⟩⟩
        · intro h r;subst j;exact f h
        · intro ne
          have gt : s.height i < s.height j := by
            by_contra! no
            have d₀ := s.separate j i ne high
            have := s.bounded i
            exact False.elim (by unfold height at no;omega)
          exact mx j hj gt
      · have ne : j ≠ i := by intro e;subst j;exact high le_rfl
        have lt := s.separate i j ne.symm (le_of_not_ge high)
        refine ⟨0,?_,by simp [ne,dv]⟩
        rw [mul_zero]
        exact read_low hp (mn j hj) (by omega)
    · have ne : j ≠ i := fun e => hj (e ▸ hi)
      exact ⟨0,by simp [off j hj,dv],by simp [ne,dv]⟩
  choose y hy dy using d
  have hq : p^(s.test i) • project p C.N y = p^k • project p C.N x := by
    rw [←map_nsmul,←map_nsmul,←sub_eq_zero,←map_sub,proj_zero]
    intro j; simpa only [Pi.sub_apply,Pi.smul_apply,nsmul_eq_mul,Nat.cast_pow] using hy j
  have hy' := paid i hi y (by rw [hq];exact K.nsmul_mem hx _)
  let w (j : ι) := (p:ℤ)^(C.A j)*y j
  have all : dv p (s.price i) (∑ j ∈ univ.erase i, w j) := by
    apply Finset.dvd_sum;intro j hj
    exact (dy j).mpr (mem_erase.mp hj).1
  have z := hy'.sub all
  change dv _ _ (∑ j : ι, w j - ∑ j ∈ univ.erase i, w j) at z
  rw [←sum_erase_add _ w (mem_univ i),add_sub_cancel_left] at z
  exact (dy i).mp z rfl

end Stair

end
end LocalDecoder
