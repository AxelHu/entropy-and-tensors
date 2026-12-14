import SpectralFlags.Difference

/-! Integral blocks and a one-step debt bound. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C : Type*} [AddCommGroup C] [Fintype C] {p n : ℕ}

def hits (H : AddSubgroup C) (χ : AddChar C ℂ) : ℤ :=
  if ∃ x : H, χ x ≠ 1 then 1 else 0

def copies (H : AddSubgroup C) (f : C → C) (v : C) : ℤ :=
  ∑ x : H, if f x = v then (1:ℤ) else 0

def block (p : ℕ) (H : AddSubgroup C) (v : C) : ℤ :=
  (p:ℤ) * copies H id v - (p+1:ℤ) * copies H (p • ·) v +
    copies H (fun x => p • (p • x)) v

lemma expand (H : AddSubgroup C) (f : C → C) (g : C → ℤ) :
    ∑ v, copies H f v * g v = ∑ x : H, g (f x) := by
  unfold copies
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma block_sum (hp : Nat.Prime p) (ann : ∀ x : C, p^n • x = 0)
    (H : AddSubgroup C) (χ : AddChar C ℂ) :
    ∑ v, block p H v * level χ p n v =
      ((p:ℤ)-1) * Fintype.card H * hits H χ := by
  let ψ := χ.compAddMonoidHom H.subtype
  have e : ∀ x : H, level ψ p n x = level χ p n x.val := by
    intro x
    unfold level killed
    apply sum_congr rfl;intro i _
    simp [ψ]
  have a : ∀ x : H, p^n • x = 0 := fun x =>
    Subtype.ext (by simp [ann])
  have h := average ψ hp a
  simp_rw [e,AddSubgroup.coe_nsmul] at h
  have R (a b x y z t : ℤ) : (a*x - b*y + z)*t = a*(x*t)-b*(y*t)+z*t := by ring
  simp_rw [block,R]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,expand,expand,expand]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at h
  simpa [ψ,hits,mul_ite] using h

def reserve (p : ℕ) (C : Type*) [Fintype C] : ℤ :=
  (p+1:ℤ) * Fintype.card C

def present (H : AddSubgroup C) (v : C) : ℤ := if v ∈ H then 1 else 0

lemma copies_nonneg (H : AddSubgroup C) (f : C → C) (v : C) :
    0 ≤ copies H f v := by
  unfold copies; exact sum_nonneg fun _ _ => by split <;> simp

lemma copies_upper (H : AddSubgroup C) (f : C → C) (v : C) :
    copies H f v ≤ Fintype.card C := by
  have e : Fintype.card H ≤ Fintype.card C :=
    Fintype.card_le_of_injective _ (Subtype.val_injective (p:=(· ∈ H)))
  calc
    _ ≤ ∑ _x : H, (1:ℤ) := sum_le_sum (fun _ _ => by split <;> simp)
    _ = (Fintype.card H:ℤ) := by simp
    _ ≤ _ := by exact_mod_cast e

lemma debt (hp : Nat.Prime p) (H K : AddSubgroup C) (h : ∀ x ∈ H, p • x ∈ K)
    (v : C) : present H v - reserve p C * present K v ≤ block p H v := by
  have direct : present H v ≤ p * copies H id v := by
    have aux := copies_nonneg H id v
    refine le_trans ?_ (le_mul_of_one_le_left aux (by exact_mod_cast hp.one_lt.le))
    unfold present
    split
    · rename_i hv
      exact le_trans (show (1:ℤ) ≤ if id (⟨v,hv⟩:H).val = v then (1:ℤ) else 0 by simp)
        (single_le_sum (f:=fun x : H => if id x.val = v then (1:ℤ) else 0)
          (fun _ _ => by dsimp;split <;> simp) (mem_univ (⟨v,hv⟩:H)))
    · exact aux
  have borrow : ((p:ℤ)+1) * copies H (p • ·) v ≤ reserve p C * present K v := by
    unfold reserve present
    split
    · rw [mul_one]
      exact mul_le_mul_of_nonneg_left (copies_upper _ _ _) (by omega)
    · rename_i hn
      have z : copies H (p • ·) v = 0 := by
        refine sum_eq_zero fun x _ => if_neg ?_
        exact fun e => hn (e ▸ h x.val x.property)
      rw [z,mul_zero,mul_zero]
  have second := copies_nonneg H (fun x => p • (p • x)) v
  unfold block
  exact (sub_le_sub direct borrow).trans (le_add_of_nonneg_right second)

end SpectralFlags
