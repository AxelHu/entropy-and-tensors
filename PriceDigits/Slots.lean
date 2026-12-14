import PriceDigits.Carry

/-! A common priority order, compatible with scaling by p on each chain. -/
noncomputable section
namespace PriceDigits
open scoped Classical

variable {J W : Type*} [LinearOrder J] [AddCommGroup W]
  {p : ℕ} [Fact p.Prime] {n : ℕ}

def slot (p : ℕ) (g : J → W) (e : J × Fin n) := (p^e.2.val) • g e.1

def price (p : ℕ) (w : J → ℝ) (e : J × Fin n) : ℝ := (p^e.2.val : ℕ) • w e.1

def key (p : ℕ) (w : J → ℝ) (e : J × Fin n) := toLex (price p w e,e.1)

def Pick (p : ℕ) (g : J → W) (w : J → ℝ) (i : J) (a : Fin n) :=
  Active (slot p g) (key p w) (i,a)

lemma pos_prime : 1 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt

omit [LinearOrder J] in
lemma unique {w : J → ℝ} (pos : ∀ i, 0 < w i) :
    Function.Injective (key (n:=n) p w) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  have he := congrArg ofLex eq
  simp only [key,ofLex_toLex,Prod.mk.injEq] at he
  obtain ⟨h,rfl⟩ := he
  simp only [price,nsmul_eq_mul,Nat.cast_pow] at h
  exact congrArg (Prod.mk i) (Fin.ext (pow_right_strictMono₀ pos_prime |>.injective
    (mul_right_cancel₀ (pos _).ne' h)))

lemma next {w : J → ℝ} (pos : ∀ i, 0 < w i) {g : J → W}
    (ann : ∀ i, (p^n) • g i = 0) (e : J × Fin n) :
    p • slot p g e = 0 ∨ ∃ j : J × Fin n, key p w e < key p w j ∧
      slot p g j = p • slot p g e ∧ price p w j = p • price p w e := by
  rcases e with ⟨i,a⟩
  by_cases lim : a.val + 1 < n
  · let b : Fin n := ⟨a.val + 1,lim⟩
    refine Or.inr ⟨(i,b),Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_),?_,?_⟩
    · simp only [price,nsmul_eq_mul,Nat.cast_pow,b]
      exact mul_lt_mul_of_pos_right (pow_right_strictMono₀ pos_prime (Nat.lt_succ_self _)) (pos _)
    · simp [slot,b,pow_succ',mul_smul]
    · simp [price,b,pow_succ',mul_smul]
  · left
    simp only [slot,← mul_smul,← pow_succ']
    rw [show a.val+1=n by omega,ann]

lemma down {w : J → ℝ} {g : J → W} (ann : ∀ i, (p^n) • g i = 0) (i : J)
    (a b : Fin n) (le : a ≤ b) (hb : Pick p g w i b) : Pick p g w i a := by
  intro h
  let H := ahead (slot p g) (key p w) (i,b)
  let t := b.val - a.val
  have ab : b.val = t+a.val := (Nat.sub_add_cancel le).symm
  have trans (x : W) (hh : x ∈ ahead (slot p g) (key p w) (i,a)) :
      p^t • x ∈ H := by
    induction hh using AddSubgroup.closure_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add];exact H.add_mem hx hy
    | neg x _ hx => rw [smul_neg];exact H.neg_mem hx
    | mem x hx =>
      obtain ⟨⟨j,c⟩,lt,rfl⟩ := hx
      by_cases top : t+c.val < n
      · refine AddSubgroup.subset_closure ⟨(j,⟨t+c.val,top⟩),?_,?_⟩
        · rw [key,key,Prod.Lex.toLex_lt_toLex] at lt ⊢
          simp only [price,nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,ab,pow_add,mul_assoc] at lt ⊢
          have hpos : 0 < (p:ℝ)^t := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
          rcases lt with hlt|⟨he,hi⟩
          · exact Or.inl (mul_lt_mul_of_pos_left hlt hpos)
          · exact Or.inr ⟨congrArg ((p:ℝ)^t * ·) he,hi⟩
        · simp [slot,pow_add,mul_smul]
      · have eq : t+c.val = (t+c.val-n) + n := (Nat.sub_add_cancel (by omega)).symm
        change p^t • (p^c.val • g j) ∈ H
        rw [← mul_smul,← pow_add,eq,pow_add,mul_smul,ann,smul_zero]
        exact H.zero_mem
  apply hb
  have h' := trans _ h
  simpa only [slot,ab,pow_add,mul_smul] using h'

end PriceDigits
