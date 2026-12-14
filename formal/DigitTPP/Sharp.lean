import DigitTPP.Bound

/-! A quantitative sharpness theorem and two counterexamples. -/
namespace DigitTPP
variable {q r d : ℕ}

lemma loss (hq : 2 ≤ q) (l : ℕ) :
    q * q^l ≤ q * (q-2)^l + 2*l*q^l := by
  induction l with
  | zero => simp
  | succ l ih =>
    have e : q = q-2+2 := by omega
    rw [pow_succ,pow_succ]
    calc
      _ ≤ (q*(q-2)^l + 2*l*q^l)*q := by rw [← mul_assoc];exact Nat.mul_le_mul_right _ ih
      _ = q*((q-2)^l*(q-2)) + 2*l*(q^l*q) + 2*(q-2)^l*q := by
        rw [show q*((q-2)^l*(q-2)) + 2*l*(q^l*q) + 2*(q-2)^l*q =
            (q-2+2)*(q-2)^l*q + 2*l*(q^l*q) by ring,← e];ring
      _ ≤ q*((q-2)^l*(q-2)) + 2*l*(q^l*q) + 2*q^l*q := by
        gcongr;omega
      _ = _ := by ring

lemma density (hr : 1 < r) (hd : 1 ≤ d) (hq : 6*r*d+2 ≤ q) :
    (d-1)*r^2*(((q^3)^r-1)*r) < d*(r * (q * (q-2)^(r-1)))^3 := by
  let l := 3*(r-1)
  have h : 2 ≤ q := by omega
  have hq' : d*(2*l) < q := by
    have : d*(2*l) ≤ 6*r*d := by
      unfold l
      rw [show d*(2*(3*(r-1)))=6*(r-1)*d by ring]
      gcongr;omega
    omega
  have hl : (d-1) * q^l < d*(q-2)^l := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
    have w := Nat.mul_le_mul_left d (loss h l)
    have v := Nat.mul_lt_mul_of_pos_right hq' (Nat.pow_pos (show 0 < q by omega) (n:=l))
    rw [show d*(q*q^l) = (d-1+1)*(q*q^l) by rw [Nat.sub_add_cancel hd]] at w
    linarith only [w,v]
  have m := Nat.mul_lt_mul_of_pos_left hl
    (show 0 < r^3*q^3 from Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  have u : (q^3)^r = q^3 * q^l := by rw [← pow_mul,← pow_add,show 3*r=3+l by unfold l;omega]
  calc
    _ ≤ (d-1)*r^2*((q^3)^r*r) := by gcongr;omega
    _ = r^3*q^3*((d-1)*q^l) := by rw [u];ring
    _ < r^3*q^3*(d*(q-2)^l) := m
    _ = _ := by unfold l;rw [mul_comm 3 (r-1),pow_mul];ring

theorem sharp (hr : 1 < r) (hd : 1 ≤ d) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (π : G →* Cyc r) (I : Type) (_ : Finite I)
        (x y z : I → G), Function.Surjective π ∧ IsCyclic π.ker ∧ UniqueTriple x y z ∧
        (d-1)*r^2*Nat.card G < d*(Nat.card I)^3 := by
  letI : NeZero r := ⟨by omega⟩
  have h : 3 ≤ 6*r*d+2 := by
    have := Nat.mul_le_mul_left (6*r) hd
    omega
  obtain ⟨G,g,f,π,I,i,x,y,z,a,b,m,n,t⟩ := cyclic_packing hr h
  exact ⟨G,g,f,π,I,i,x,y,z,a,b,t,by rw [m,n]; exact density hr hd le_rfl⟩

theorem violation (hr : 1 < r) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (π : G →* Cyc r) (I : Type) (_ : Finite I)
        (x y z : I → G), Function.Surjective π ∧ IsCyclic π.ker ∧ UniqueTriple x y z ∧
        r^2*Nat.card G < (2*r-1)*(Nat.card I)^3 := by
  obtain ⟨G,g,f,π,I,i,x,y,z,a,b,t,w⟩ := sharp hr (d:=2) (by decide)
  simp only [Nat.reduceSub,one_mul] at w
  exact ⟨G,g,f,π,I,i,x,y,z,a,b,t,w.trans_le (Nat.mul_le_mul_right _ (by omega))⟩

theorem concrete :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (π : G →* Cyc 2) (I : Type) (_ : Finite I)
        (x y z : I → G), Function.Surjective π ∧ IsCyclic π.ker ∧ UniqueTriple x y z ∧
        Nat.card G = 235296 ∧ Nat.card I = 70 ∧ 4*Nat.card G < 3*(Nat.card I)^3 := by
  obtain ⟨G,g,f,π,I,i,x,y,z,a,b,m,n,t⟩ :=
    cyclic_packing (r:=2) (q:=7) (by decide) (by decide)
  exact ⟨G,g,f,π,I,i,x,y,z,a,b,t,m,n,by rw [m,n];decide⟩

end DigitTPP
