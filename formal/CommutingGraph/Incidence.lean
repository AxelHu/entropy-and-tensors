import CommutingGraph.Rectangle

/-! Oriented edge lists for simple graphs. Replacing a single label by the
identity removes all constraints at that vertex. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement

variable {V : Type*} [DecidableEq V]

def Simple (E : Finset (V × V)) := ∀ a ∈ E, a.swap ∉ E

def adj (E : Finset (V × V)) (i j : V) := (i,j) ∈ E ∨ (j,i) ∈ E

section
omit [Group H]

def put (f : V → H) (i : V) (x : H) : V → H :=
  fun j => if j = i then x else f j

@[simp] lemma put_eq (f : V → H) (i : V) (x : H) : put f i x i = x := by simp [put]

lemma put_ne (f : V → H) {i j : V} (h : j ≠ i) (x : H) : put f i x j = f j :=
  if_neg h

@[simp] lemma put_put (f : V → H) (i : V) (x y : H) :
    put (put f i x) i y = put f i y := by
  funext k;by_cases h : k = i <;> simp [put,h]

lemma put_comm (f : V → H) {i j : V} (h : i ≠ j) (x y : H) :
    put (put f i x) j y = put (put f j y) i x := by
  funext k; by_cases he : k = i
  · subst k;simp [put,h]
  simp [put,he]

end

def holds (N : Subgroup H) (E : Finset (V × V)) (f : V → H) :=
  ∀ a ∈ E, ⁅f a.1,f a.2⁆ ∈ N

def atNode (N : Subgroup H) (E : Finset (V × V)) (f : V → H) (i : V) (x : H) :=
  ∀ k, k ≠ i → adj E i k → ⁅x,f k⁆ ∈ N

variable {N J : Subgroup H} {E F : Finset (V × V)} {f : V → H} {i j : V} {x y : H}

lemma swapped {a b : H} (h : ⁅a,b⁆ ∈ N) : ⁅b,a⁆ ∈ N := by
  rw [←commutatorElement_inv];exact N.inv_mem h

lemma holds_iff :
    holds N E (put f i x) ↔ holds N E (put f i 1) ∧ atNode N E f i x := by
  constructor
  · intro h
    constructor
    · rintro ⟨a,b⟩ hab
      by_cases ha : a = i
      · subst a;simp [commutatorElement_def]
      by_cases hb : b = i
      · subst b;simp [commutatorElement_def]
      simpa [put,ha,hb] using h _ hab
    · intro k hk hi
      rcases hi with he|he
      · simpa [put,hk] using h _ he
      · exact swapped (by simpa [put,hk] using h _ he)
  · rintro ⟨h,hx⟩ ⟨a,b⟩ hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · subst b;simp
      simpa [put,hb] using hx b hb (Or.inl hab)
    by_cases hb : b = i
    · subst b;simpa [put,ha] using swapped (hx a ha (Or.inr hab))
    simpa [put,ha,hb] using h _ hab

lemma node_disjoint (h : ¬adj E i j) :
    atNode N E (put f j y) i x ↔ atNode N E f i x := by
  have he (k : V) (hk : adj E i k) : put f j y k = f k :=
    put_ne _ (by rintro rfl;contradiction) _
  exact ⟨fun a k h₁ h₂ => by rw [←he k h₂];exact a k h₁ h₂,
    fun a k h₁ h₂ => by rw [he k h₂];exact a k h₁ h₂⟩

end CommutingGraph
