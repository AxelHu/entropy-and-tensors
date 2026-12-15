import CircuitProof.Circuit

/-! A finite certificate for a partial tracking request on a binary target.
Each row of the cut is separately a dependence.  Only untracked columns
may be shared between rows. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

abbrev binary (B : J → X → F) : Datum where
  X := X
  I := J
  W _ := F
  r := B

def ask (B : J → X → F) (M : Set J) (f : J → C) (b : J → Bool) :
    Track (circ C) (binary B) := fun j c p ↦ j ∈ M ∧ f j = c ∧ b j = p

def Rel (B : J → X → F) (S : Set J) : Prop :=
  ∀ x, (∑ j, if j ∈ S then B j x else 0) = 0

def Covers (M : Set J) (f : J → C) (S : Set J) : Prop :=
  ∀ c, ∃ j ∈ S, j ∈ M ∧ f j = c

def Pure (M : Set J) (f : J → C) (b : J → Bool) (S : Set J) : Prop :=
  S ⊆ M ∧ Function.Bijective (fun j : S ↦ f j.val) ∧ ∃ r, ∀ j ∈ S, b j = r

def Cut (B : J → X → F) (M : Set J) (f : J → C) (b : J → Bool) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (s : K → Set J),
    (∀ j ∈ M, ∃! k, j ∈ s k) ∧
    ∀ k, Rel B (s k) ∧ (Covers M f (s k) → Pure M f b (s k))

def support (g : J → F → F) : Set J := {j | g j 1 ≠ g j 0}

lemma diff_bit (g : F → F) (z : F) :
    g z - g 0 = if g 1 ≠ g 0 then z else 0 := by
  have h : ∀ z : F,
      z = 1 ∨ z = 0 := by decide
  rcases h z with rfl|rfl
  · exact (by decide : ∀ a b : F, a - b = if a ≠ b then (1:F) else 0) _ _
  · simp

lemma support_rel (z : X) (hz : ∀ j, B j z = 0) (g : J → F → F)
    (eq : ∀ x y, ∑ i, g i (B i x) = ∑ i, g i (B i y)) :
    Rel B (support g) := by
  intro x
  have e := sub_eq_zero.mpr (eq x z)
  rw [← sum_sub_distrib] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro j _
  rw [hz,diff_bit]
  by_cases h : g j 1 = g j 0 <;> simp [support,h]

lemma read_support {s : Set J} {g : J → F → F}
    (tr : ∀ i c p, ask B M f b i c p → ∃ e : (binary B).W i = F,
      ∀ z, g i z = if i ∈ s then cast e z else 0) :
    ∀ j ∈ M, j ∈ support g ↔ j ∈ s := by
  intro j hj
  obtain ⟨e,h⟩ := tr j _ _ ⟨hj,rfl,rfl⟩
  have t : ∀ z : F, g j z = if j ∈ s then z else 0 := h
  by_cases u : j ∈ s <;> simp [u,support,t]

theorem cut_of_proof (z : X) (hz : ∀ j, B j z = 0)
    (h : Proves (ask B M f b)) : Cut B M f b := by
  obtain ⟨K,fin,S,U,w⟩ := controls h
  unfold Witness at w
  choose g e tr pr using w
  have mem : ∀ k j, j ∈ M → (j ∈ support (g k) ↔ j ∈ S k) :=
    fun k ↦ read_support (tr k)
  refine ⟨K,fin,fun k ↦ support (g k),?_,fun k ↦ ⟨support_rel z hz _ (e k),?_⟩⟩
  · intro j hj
    obtain ⟨k,hk,u⟩ := U j _ _ ⟨hj,rfl,rfl⟩
    exact ⟨k,(mem k j hj).mpr hk,fun l hl ↦ u l ((mem l j hj).mp hl)⟩
  intro cov
  have rich : Rich (ask B M f b) (S k) := by
    intro c
    obtain ⟨i,hi,hm,hf⟩ := cov c
    exact ⟨i,b i,⟨hm,hf,rfl⟩,(mem k i hm).mp hi⟩
  obtain ⟨idx,r,uniq,off⟩ := pr k rich
  have ind : ∀ c, idx c ∈ M := by
    intro c
    obtain ⟨i,p,u,hi⟩ := rich c
    rw [← (uniq _ _ _ u hi).1]
    exact u.1
  have sub : support (g k) ⊆ M := by
    intro j h
    by_contra hn
    have o := off j (fun c he ↦ hn (he.symm ▸ ind c))
    exact h ((o 1).trans (o 0).symm)
  have one : ∀ i ∈ support (g k), i = idx (f i) ∧ b i = r := by
    intro i hi
    exact uniq _ _ _ ⟨sub hi,rfl,rfl⟩ ((mem k i (sub hi)).mp hi)
  refine ⟨sub,⟨fun {i j} he ↦ ?_,fun c ↦ ?_⟩,r,fun i hi ↦ (one i hi).2⟩
  · exact Subtype.ext ((one _ i.property).1.trans
      ((congrArg idx he).trans (one _ j.property).1.symm))
  · obtain ⟨i,hi,_,hf⟩ := cov c
    exact ⟨⟨i,hi⟩,hf⟩

end
end CircuitProof
