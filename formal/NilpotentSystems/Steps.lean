import NilpotentSystems.Binomial

/-! Each step of positive weighted cost drops the available scalar degree. -/
noncomputable section
namespace NilpotentSystems
open Set Filter Subgroup Group
open scoped BigOperators Classical commutatorElement

variable {J : Type} {w : J → ℕ} {n m : ℕ} {p q : Input J → ℕ}
  {i : J}

def Moves (w : J → ℕ) (n : ℕ) (p : Input J → ℕ) (i : J) :=
  ∃ r, Token w (n-w i) r ∧ (n < w i → ∀ x, r x = 0) ∧
    ∀ x, p (x + unit i) = r x + p x

lemma flat (h : ∀ x, p (x+unit i) = p x) : Moves w n p i :=
  ⟨_,Token.constant _ 0,fun _ _ => rfl,fun x => by simp [h]⟩

lemma stepped_mul {r : Input J → ℕ} (hr : Token w (n-w i) r)
    (h₀ : n < w i → ∀ x, r x = 0) (hq : Token w m q) :
    Token w (n+m-w i) (fun x => r x * q x) := by
  by_cases h : n < w i
  · simpa [h₀ h] using (Token.constant (w:=w) (n+m-w i) 0)
  exact (hr.mul hq).raise (by omega)

lemma Token.step (hp : Token w n p) (i : J) : Moves w n p i := by
  induction hp with
  | const c => exact flat fun _ => rfl
  | binom j k =>
    by_cases h : j = i
    · subst j
      cases k with
      | zero => exact flat fun _ => by simp
      | succ k =>
        refine ⟨_,(Token.binom (w:=w) i k).raise (by rw [Nat.succ_mul];omega),?_,?_⟩
        · intro hh;rw [Nat.succ_mul] at hh;omega
        · intro x
          simp [unit_at,Nat.choose_succ_succ]
    exact flat fun x => by simp [unit_at,h]
  | add _ _ ih jk =>
    obtain ⟨r,hr,h₀,he⟩ := ih
    obtain ⟨s,hs,h₁,hf⟩ := jk
    refine ⟨_,hr.add hs,fun h x => by simp [h₀ h,h₁ h],fun x => ?_⟩
    dsimp only
    rw [he,hf]
    omega
  | @mul n m p q hp hq ih jk =>
    obtain ⟨r,hr,h₀,he⟩ := ih
    obtain ⟨s,hs,h₁,hf⟩ := jk
    have ha := stepped_mul hr h₀ hq
    have hb := stepped_mul hs h₁ ((hr.raise (Nat.sub_le _ _)).add hp)
    rw [Nat.add_comm m n] at hb
    refine ⟨_,ha.add hb,?_,?_⟩
    · intro h x
      simp [h₀ (by omega),h₁ (by omega)]
    · intro x
      dsimp only
      rw [he,hf,mul_add,add_mul (r x) (p x) (q x),Nat.mul_comm (s x)]
      omega
  | raise _ h ih =>
    obtain ⟨r,hr,h₀,he⟩ := ih
    exact ⟨_,hr.raise (Nat.sub_le_sub_right h _),fun h' => h₀ (by omega),he⟩

end NilpotentSystems
