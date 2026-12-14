import SpectralFlags.Mass

/-! The complete joint histogram at all conductor cutoffs with prescribed pullback. -/
noncomputable section
namespace SpectralFlags
open Finset
open scoped Classical
variable {C Z : Type*} [AddCommGroup C] [AddCommGroup Z]
  [Fintype C] [Fintype Z]
variable {V W : ℕ → AddSubgroup C} {a : ℕ → ℤ} {p n k : ℕ}
  {f g : C →+ Z} {J : AddSubgroup Z}

lemma matched (mon : Monotone V) (mon' : Monotone W)
    (size : ∀ i ≤ n, Fintype.card (V i) = Fintype.card (W i))
    (hk : k ≤ n) (left : J.comap f = V k) (right : J.comap g = W k)
    {i : ℕ} (hi : i ≤ n) : mass f (V i) J = mass g (W i) J := by
  have int : Fintype.card ↥(V i ⊓ J.comap f) = Fintype.card ↥(W i ⊓ J.comap g) := by
    rw [left,right]
    rcases le_total i k with h|h
    · rw [inf_eq_left.mpr (mon h),inf_eq_left.mpr (mon' h)];exact size i hi
    · rw [inf_eq_right.mpr (mon h),inf_eq_right.mpr (mon' h)];exact size k hk
  have e := mass_formula f (V i) J
  rw [int,← mass_formula g,size i hi] at e
  exact mul_right_cancel₀ (by simp) e

lemma fold (mon : Monotone V) (χ : AddChar C ℂ) (j : ℕ) (h : ∀ x : V j, χ x = 1) :
    schedule V a p j χ = 0 := by
  refine sum_eq_zero fun i hi => ?_
  have e : hits (V (i+1)) χ = 0 := by
    refine if_neg ?_
    rintro ⟨x,hx⟩
    exact hx (h ⟨x.val,mon (Nat.succ_le_of_lt (mem_range.mp hi)) x.property⟩)
  rw [e,mul_zero,mul_zero]

def test (V : ℕ → AddSubgroup C) (a : ℕ → ℤ) (p n : ℕ)
    (f : C →+ Z) (J : AddSubgroup Z) (Φ : ℤ → ℂ) : ℂ :=
  ∑ ψ : AddChar Z ℂ, silent J ψ * Φ (schedule V a p n (ψ.compAddMonoidHom f))

lemma peel (mon : Monotone V) (Φ : ℤ → ℂ) :
    let r := a (n+1) * (((p:ℤ)-1) * Fintype.card (V (n+1)))
    test V a p (n+1) f J Φ =
      test V a p n f J (fun t => Φ (t+r)) + mass f (V (n+1)) J * (Φ 0 - Φ r) := by
  intro r
  unfold test mass
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun ψ _ => ?_
  let χ := ψ.compAddMonoidHom f
  by_cases h : ∀ x : V (n+1), χ x = 1
  · have e : ∀ x : V n, χ x = 1 := fun x =>
      h ⟨x.val, mon (Nat.le_succ n) x.property⟩
    rw [fold mon χ _ h,fold mon χ _ e,show silent (V (n+1)) χ = 1 from if_pos h]
    ring_nf
  · have e : schedule V a p (n+1) χ = schedule V a p n χ + r := by
      have val : hits (V (n+1)) χ = 1 := if_pos (not_forall.mp h)
      unfold schedule
      rw [sum_range_succ,val,mul_one]
    rw [e,show silent (V (n+1)) χ = 0 from if_neg h,mul_zero,zero_mul,add_zero]

theorem joint (mon : Monotone V) (mon' : Monotone W)
    (size : ∀ i ≤ n, Fintype.card (V i) = Fintype.card (W i))
    (hk : k ≤ n) (left : J.comap f = V k) (right : J.comap g = W k)
    (Φ : ℤ → ℂ) : test V a p n f J Φ = test W a p n g J Φ := by
  suffices aux : ∀ m ≤ n, ∀ Ψ : ℤ → ℂ, test V a p m f J Ψ = test W a p m g J Ψ from
    aux n le_rfl Φ
  intro m
  induction m with
  | zero => intro _ Ψ; simp [test,schedule]
  | succ m ih =>
    intro h Ψ
    rw [peel mon,peel mon',size _ h,matched mon mon' size hk left right h,ih (by omega)]

end SpectralFlags
