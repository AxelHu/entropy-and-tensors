import PriceDigits.Uniform

/-! The first unused digit determines an order on labels, not just on slots. -/
noncomputable section
namespace PriceDigits
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

lemma prefix_size (s : Fin n → Prop) (init : ∀ i j, i ≤ j → s j → s i) :
    ∃ h ≤ n, (∀ i : Fin n, s i ↔ i.val < h) ∧ budget p s + 1 = p^h := by
  have pp := (Fact.out : p.Prime).pos
  induction n with
  | zero => exact ⟨0,le_rfl,(fun i => Fin.elim0 i),by simp [budget]⟩
  | succ n ih =>
    by_cases h : s 0
    · obtain ⟨r,lr,hr,eq⟩ := ih (fun i : Fin n => s i.succ)
        (fun i j le => init _ _ (Fin.succ_le_succ_iff.mpr le))
      refine ⟨r+1,Nat.succ_le_succ lr,?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simp [h]
        | succ i => simpa using hr i
      have e : budget p s = p-1 + p * budget p (fun i : Fin n => s i.succ) := by
        unfold budget
        rw [Fin.sum_univ_succ,Finset.mul_sum]
        simp [h,pow_succ,mul_ite,mul_comm,mul_assoc]
      rw [e,pow_succ',← eq,mul_add,mul_one]
      omega
    · have nn : ∀ i, ¬ s i := fun i hi => h (init _ _ (Fin.zero_le i) hi)
      exact ⟨0,Nat.zero_le _,by simp [nn],by simp [budget,nn]⟩

variable {J W : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W]
  {w : J → ℝ} {g : J → W}

def score (m : J → ℕ) (w : J → ℝ) (i : J) := (m i+1) • w i

omit [Fintype J] in
lemma picked_lt (pos : ∀ i, 0 < w i) (ann : ∀ i, (p^n) • g i = 0)
    {e : J × Fin n} (he : Active (slot p g) (key p w) e) :
    price p w e < score (greedy p n g w) w e.1 := by
  obtain ⟨h,_,hs,eq⟩ := prefix_size (p:=p) _ (down (w:=w) ann e.1)
  have lt := (hs e.2).mp he
  rw [score,greedy,eq,price,nsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow,Nat.cast_pow]
  exact mul_lt_mul_of_pos_right (pow_right_strictMono₀ pos_prime lt) (pos _)

theorem overflow (pos : ∀ i, 0 < w i) (ann : ∀ i, (p^n) • g i = 0)
    (i : J) : (greedy p n g w i + 1) • g i ∈ ahead g (score (greedy p n g w) w) i := by
  let m := greedy p n g w
  let H := ahead g (score m w) i
  have all (e : J × Fin n) (he : score m w i ≤ price p w e)
      (base : score m w i < score m w e.1 ∨ ¬ Active (slot p g) (key p w) e) :
      slot p g e ∈ H := by
    induction e using (measure (fuel (key (n:=n) p w))).wf.induction with
    | h e ih =>
      rcases base with ok|off
      · exact H.nsmul_mem (AddSubgroup.subset_closure ⟨e.1,ok,rfl⟩) _
      have hl : ahead (slot p g) (key p w) e ≤ H := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨j,hj,rfl⟩
        have le : price p w e ≤ price p w j :=
          (Prod.Lex.toLex_lt_toLex.mp hj).elim (fun t => t.le) (fun t => t.1.le)
        refine ih j (earlier _ hj) (he.trans le) ?_
        by_cases hj' : Active (slot p g) (key p w) j
        · exact Or.inl (lt_of_le_of_lt (he.trans le) (picked_lt pos ann hj'))
        · exact Or.inr hj'
      exact hl (not_not.mp off)
  obtain ⟨h,le,hs,eq⟩ := prefix_size (p:=p) _ (down (w:=w) ann i)
  rw [greedy,eq]
  rcases le.eq_or_lt with rfl|lt
  · rw [ann]
    exact H.zero_mem
  · apply all (i,⟨h,lt⟩)
    · rw [score,price,show m i + 1 = p^h from eq]
    · exact Or.inr (fun t => (Nat.lt_irrefl h) ((hs _).mp t))

end PriceDigits
