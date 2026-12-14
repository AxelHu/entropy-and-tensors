import PriceDigits.Lower

/-! Exact price support at every p-adic precision. -/
noncomputable section
namespace PriceDigits
open MatchTPP

variable {J W : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime] {n : ℕ} {g : J → W} {w : J → ℝ} {e : J × Fin n}

def Survives (r : ℕ) (g : J → W) (a : J → ℕ) :=
  prod (AddMonoidAlgebra.of (ZMod r) W) g a ≠ 0

omit [LinearOrder J] in
theorem charge (p : ℕ) [Fact p.Prime] (b : ℕ) {a : J → ℕ}
    (h : zeroFree g a) :
    (p : Alg (p^(b+1)) W)^b * prod (AddMonoidAlgebra.of (ZMod (p^(b+1))) W) g a ≠ 0 := by
  let r := p^(b+1)
  let x := prod (AddMonoidAlgebra.of (ZMod r) W) g a
  have unit : IsUnit (x.coeff 0) := by
    have h1 := survive r (repeat_free g a h)
    rw [Fintype.prod_sigma] at h1
    simpa [x,prod] using h1
  intro hz
  have z : (p : ZMod r)^b • x = 0 := by
    rw [Algebra.smul_def,map_pow,map_natCast]
    exact hz
  have hzero := congrArg (fun u : Alg r W => u.coeff 0) z
  simp only [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,smul_eq_mul,
    AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at hzero
  have bad : (p:ZMod r)^b = 0 := unit.mul_right_cancel (by rw [hzero,zero_mul])
  rw [← Nat.cast_pow,CharP.cast_eq_zero_iff] at bad
  have pp := (Fact.out : p.Prime)
  exact (Nat.not_dvd_of_pos_of_lt (pow_pos pp.pos b)
    (pow_lt_pow_right₀ pp.one_lt (Nat.lt_succ_self b))) bad

theorem Top.threshold (h : Top p n g w e) (b : ℕ) :
    IsGreatest {v : ℝ | ∃ a, Survives (p^(b+1)) g a ∧ cost w a = v}
      (cost w (greedy p n g w) + b • ((p-1) • price p w e)) := by
  let δ := AddMonoidAlgebra.of (ZMod (p^(b+1))) W
  have kill : (p : Alg (p^(b+1)) W)^(b+1) = 0 := by
    letI : CharP (Alg (p^(b+1)) W) (p^(b+1)) := MatchTPP.charP
    rw [← Nat.cast_pow,CharP.cast_eq_zero _ (p^(b+1))]
  constructor
  · refine ⟨_,h.extend δ b kill (charge p b (box h.pos h.ann).free),?_⟩
    rw [cost_add,cost_bump,mul_comm (p^e.2.val) _,mul_smul,mul_smul,price]
  · rintro _ ⟨a,ha,rfl⟩
    have bnd := h.mixed δ b 1 (by rw [one_mul,kill]) a 0
      (by rw [pow_zero,one_mul,one_mul];exact ha)
    simpa using bnd

omit [Fact p.Prime] in
theorem find_top (pos : ∀ i, 0 < w i) (hn : 0 < n)
    (ann : ∀ i, (p^n) • g i = 0) (nz : ∃ i, g i ≠ 0) :
    ∃ e : J × Fin n, Top p n g w e := by
  classical
  let s := Finset.univ.filter fun e : J × Fin n => slot p g e ≠ 0
  obtain ⟨i,hi⟩ := nz
  have ne : s.Nonempty := ⟨(i,⟨0,hn⟩),by simp [s,slot,hi]⟩
  obtain ⟨j,hj,ma⟩ := Finset.exists_max_image s (key p w) ne
  exact ⟨j,pos,ann,(Finset.mem_filter.mp hj).2,fun i h => ma i
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

end PriceDigits
