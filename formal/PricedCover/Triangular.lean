import PricedCover.Pivot

/-! The principal minors of a Kronecker product of echelon rows are
invertible. It suffices to test the socle; no determinant is needed. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

lemma cancel_unit (b : ℤ) (h : IsCoprime (p:ℤ) b) (z : Cyc p m)
    (pz : p • z = 0) (bz : (b:Cyc p m)*z = 0) : z = 0 := by
  obtain ⟨a,c,h⟩ := h
  rw [nsmul_eq_mul] at pz
  have e := congrArg (fun n : ℤ => (n : Cyc p m)) h
  simp only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one] at e
  calc
    z = ((a:Cyc p m)*p+c*(b:Cyc p m))*z := by rw [e,one_mul]
    _ = 0 := by rw [add_mul,mul_assoc,pz,mul_zero,mul_assoc,bz,mul_zero,add_zero]

variable [Fintype V] {f : V → ℕ} {M : V → V → ℤ}

def act (M : V → V → ℤ) (z : V → Cyc p m) (e : V) :=
  ∑ d, (M e d : Cyc p m) * z d

lemma socle (diag : ∀ v, IsCoprime (p:ℤ) (M v v))
    (low : ∀ v w, w ≠ v → f w ≤ f v → (p:ℤ) ∣ M v w)
    (z : V → Cyc p m) (hz : p • z = 0) (h : act M z = 0) : z = 0 := by
  classical
  by_contra ne
  let D := univ.filter fun v => z v ≠ 0
  have dn : D.Nonempty := by
    by_contra a
    apply ne; funext i
    by_contra ni
    exact a ⟨i,mem_filter.mpr ⟨mem_univ _,ni⟩⟩
  obtain ⟨e,he,mx⟩ := exists_max_image D f dn
  have off (d : V) (_ : d ∈ univ) (hd : d ≠ e) : (M e d : Cyc p m) * z d = 0 := by
    by_cases hd₀ : z d = 0
    · rw [hd₀,mul_zero]
    have ha := mx d (mem_filter.mpr ⟨mem_univ _,hd₀⟩)
    obtain ⟨b,hb⟩ := low e d hd ha
    rw [hb,Int.cast_mul,Int.cast_natCast,mul_comm (p:Cyc p m),mul_assoc,←nsmul_eq_mul]
    change _ * (p • z) d = 0
    rw [hz,Pi.zero_apply,mul_zero]
  have a : ∑ d, (M e d : Cyc p m) * z d = 0 := congrFun h e
  rw [sum_eq_single_of_mem e (mem_univ _) off] at a
  exact (mem_filter.mp he).2 (cancel_unit _ (diag e) _ (congrFun hz e) a)

lemma triangular (diag : ∀ v, IsCoprime (p:ℤ) (M v v))
    (low : ∀ v w, w ≠ v → f w ≤ f v → (p:ℤ) ∣ M v w) :
    Injective (act (p:=p) (m:=m) M) := by
  intro x y eq
  let z := x-y
  have h : act M z = 0 := by
    funext i
    simp only [act,z,Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.zero_apply,sub_eq_zero]
    exact congrFun eq i
  have aux (k : ℕ) (hk : p^k • z = 0) : z = 0 := by
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      rw [pow_succ',mul_smul] at hk
      apply ih
      apply socle diag low _ hk
      funext i
      have hh := congrFun h i
      change ∑ d, (M i d : Cyc p m) * z d = 0 at hh
      simp only [act,Pi.smul_apply,nsmul_eq_mul,mul_left_comm (M i _ : Cyc p m)
        (↑(p^k:ℕ)),←mul_sum,hh,mul_zero,Pi.zero_apply]
  exact sub_eq_zero.mp (aux m (killVec z))

variable [Fintype I]
def weight (e : I → V) := ∑ i, level (e i)
def mat (x : I → V → V → ℤ) (e d : I → V) := ∏ i, x i (e i) (d i)

lemma drop_site (e d : I → V) (ne : d ≠ e) (le : weight d ≤ weight e) :
    ∃ i, level (d i) < level (e i) := by
  by_contra! h
  have lt : ∃ i, level (e i) < level (d i) := by
    by_contra! z
    exact ne (funext fun i => level_inj ((z i).antisymm (h i)))
  obtain ⟨i,hi⟩ := lt
  exact (not_lt.mpr le) (sum_lt_sum (fun j _ => h j) ⟨i,mem_univ _,hi⟩)

lemma principal (hp : p.Prime) (x : I → V → V → ℤ)
    (diag : ∀ i v, ¬dv p 1 (x i v v))
    (low : ∀ i v w, level w < level v → dv p 1 (x i v w))
    (D : Finset (I → V)) :
    Injective (act (p:=p) (m:=m) (fun e d : D => mat x e d)) := by
  classical
  apply triangular (f:=fun e : D => weight (e:I→V))
  · intro e
    unfold mat
    have prime : Prime (p:ℤ) := by simpa [Int.prime_iff_natAbs_prime] using hp
    apply IsCoprime.prod_right
    intro i _
    exact prime.coprime_iff_not_dvd.mpr (by simpa [dv] using diag i (e.val i))
  intro e d ne le
  obtain ⟨i,hi⟩ := drop_site e.val d.val (fun h => ne (Subtype.ext h)) le
  exact (show (p:ℤ) ∣ x i (e.val i) (d.val i) from by
      simpa [dv] using low i _ _ hi).trans (dvd_prod_of_mem _ (mem_univ i))

end
end PricedCover
