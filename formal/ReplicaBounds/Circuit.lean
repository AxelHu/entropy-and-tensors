import ReplicaBounds.Rank

/-!
Tree normalization leaves gains on the three nonidentity Pauli
labels. Loop tests recover all ternary gains up to one reflection.
Closing a twisted loop by an alternating four-cycle gives −2.
-/
namespace ReplicaBounds
namespace Gain

abbrev T := ZMod 3

def fixed (g : T) : ℕ := if g = 0 then 4 else 1

theorem shift_test {I : Type*} (g h : I → T)
    (single : ∀ i, fixed (g i) = fixed (h i))
    (pair : ∀ i j, fixed (g i - g j) = fixed (h i - h j)) :
    g = h ∨ g = fun i => -h i := by
  have lemma₁ : ∀ a b : T, a ≠ 0 → fixed a = fixed b → a=b ∨ a= -b := by decide
  have lemma₂ : ∀ a u v : T, a ≠ 0 → fixed u = fixed v →
      fixed (a-u) = fixed (a-v) → u=v := by decide
  have neg : ∀ a : T, fixed (-a) = fixed a := by decide
  by_cases hg : ∃ i, g i ≠ 0
  · obtain ⟨i,hi⟩ := hg
    rcases lemma₁ _ _ hi (single i) with s|s
    · left
      exact funext fun j => lemma₂ (g i) _ _ hi (single j) (by rw [pair,s])
    · right
      exact funext fun j => lemma₂ (g i) _ _ hi (by rw [neg,single]) (by
        rw [pair,s,neg_sub_neg,← neg_sub (h j) (h i),neg])
  · push Not at hg
    left
    exact funext fun i => (by decide : ∀ a b : T,
        a=0 → fixed a = fixed b → a=b) _ _ (hg i) (single i)

def twisted (g : T) : ℤ :=
  1 + ∑ a : T, (if a+g = a then (1:ℤ) else -1)

theorem negative : ∀ g : T, g ≠ 0 → twisted g = -2 := by decide

def act (orientation : Bool) (gain a : T) := gain + if orientation then -a else a

theorem orientation : ∀ g : T, ∃! a : T, act true g a = a := by
  intro g
  exact ⟨-g, (by decide : ∀ x : T, act true x (-x) = -x) g,
    fun a ha => (by decide : ∀ x y : T, act true x y = y → y = -x) g a ha⟩

end Gain
end ReplicaBounds
