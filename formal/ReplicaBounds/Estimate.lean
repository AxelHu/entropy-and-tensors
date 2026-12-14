import ReplicaBounds.Balance

/-!
Accounting over all rows and over the entire sequence of Walsh
bundles, using integer squares (there is no square-root rounding).
-/
namespace ReplicaBounds

variable {J : Type*} [Fintype J]

def signable (B m : ℤ) (t : ℤ × (J → ℤ)) :=
  0 ≤ t.1 ∧ t.1 < B ∧ energy t.2 ≤ m

theorem round_all (B m : ℤ) (L : List (ℤ × (J → ℤ))) (x : J → ℤ)
    (h : ∀ t ∈ L, signable B m t) :
    ∃ a : List ℤ, a.length = L.length ∧
      List.Forall₂ (fun l t => l=t.1 ∨ l=t.1-B) a L ∧
      4 * energy (x + (List.zipWith (fun l t => fun j => l*t.2 j) a L).sum)
        ≤ 4 * energy x + L.length * B^2 * m := by
  induction L generalizing x with
  | nil => exact ⟨[],by simp⟩
  | cons t L ih =>
    obtain ⟨ha,hb,hm⟩ := h t (by simp)
    obtain ⟨l,hl,p⟩ := round_step x t.2 t.1 B ha hb
    obtain ⟨a,len,hs,q⟩ := ih (x + (fun j => l*t.2 j))
      (fun u hu => h u (by simp [hu]))
    refine ⟨l::a,by simp [len],.cons hl hs,?_⟩
    simp only [List.zipWith_cons_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one, ← add_assoc]
    apply q.trans
    change 4 * energy (x+(fun j => l*t.2 j)) ≤ _ at p
    have e := mul_le_mul_of_nonneg_left hm (sq_nonneg B)
    linarith

inductive Corrections (B : ℤ) : ℤ → ℤ → Prop
| nil : Corrections B 0 0
| cons {e e' c t : ℤ} (step : c^2 ≤ 4*B^2*e) (next : 4*e' ≤ e)
    (tail : Corrections B e' t) : Corrections B e (c+t)

theorem cost_all {B e t : ℤ} (h : Corrections B e t) :
    t^2 ≤ 16*B^2*e := by
  induction h with
  | nil => simp
  | @cons e e' c t step bound tail ih =>
    have p := mul_le_mul_of_nonneg_left bound (sq_nonneg B)
    linarith [sq_nonneg (c-t)]

theorem cost_trade {B m e t rows turns : ℤ}
    (h : Corrections B e t) (energyCap : 4*e ≤ (m+2)^2)
    (hB : 0 ≤ B) (size : B ≤ 4*m) (steps : 2*turns ≤ 2*rows+t)
    (init : rows ≤ B*(m+2)) : turns ≤ 8*m*(m+2) := by
  have p := cost_all h
  have q := mul_le_mul_of_nonneg_left energyCap (sq_nonneg B)
  have s : 0 ≤ m+2 := by linarith
  have b : t ≤ 2*B*(m+2) := by
    have z : t^2 ≤ (2*B*(m+2))^2 := by linarith
    by_contra! f
    have g : 0 ≤ 2*B*(m+2) := mul_nonneg (by linarith) s
    exact (not_lt.mpr z) (pow_lt_pow_left₀ f g (by decide))
  linarith [mul_le_mul_of_nonneg_right size s]

end ReplicaBounds
