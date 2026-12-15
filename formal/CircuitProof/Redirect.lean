import CircuitProof.Token

/-! Pushing a pointed component through a morphism, even with unrelated fibres. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

def carry (γ : Track D E) (s : Set D.I) : Set E.I :=
  {j | ∃ i p, γ j i p ∧ i ∈ s}

def send (h : Morph D E γ) (g : ∀ i, D.W i → F) (j : E.I) (z : E.W j) : F :=
  ∑ i, if h.α i = some j then g i (h.σ j i z) else 0

lemma carry_iff (h : Morph D E γ) (s : Set D.I) {j i b} (r : γ j i b) :
    j ∈ carry γ s ↔ i ∈ s := by
  refine ⟨?_,fun hi ↦ ⟨i,b,r,hi⟩⟩
  rintro ⟨k,q,rk,hk⟩
  have hk' := (h.respect _ _ _ r).2.2.1 _ (h.respect _ _ _ rk).2.1
  exact hk' ▸ hk

lemma send_sum (h : Morph D E γ) (g : ∀ i, D.W i → F)
    (eq : ∀ x y, ∑ i, g i (D.r i x) = ∑ i, g i (D.r i y)) (x y : E.X) :
    ∑ j, send h g j (E.r j x) = ∑ j, send h g j (E.r j y) := by
  rw [← sub_eq_zero, ← sum_sub_distrib]
  simp only [send, ← sum_sub_distrib]
  have e := sub_eq_zero.mpr (eq (h.θ x) (h.θ y))
  rw [← sum_sub_distrib] at e
  rw [sum_comm, ← e]
  refine sum_congr rfl fun i _ ↦ ?_
  cases hh : h.α i with
  | none => simp [h.sink i hh x y]
  | some j =>
    rw [sum_eq_single j]
    · simp [h.hit i j hh]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp

lemma send_hit (h : Morph D E γ) (g : ∀ i, D.W i → F)
    {j i b} (r : γ j i b) (z : E.W j) :
    send h g j z = g i (h.σ j i z) := by
  obtain ⟨_,hi,hu,_⟩ := h.respect _ _ _ r
  unfold send
  rw [sum_eq_single i]
  · exact if_pos hi
  · exact fun k _ hk ↦ if_neg (fun ha ↦ hk (hu _ ha))
  · simp

lemma send_copy (h : Morph D E γ) {g : ∀ i, D.W i → F} {s : Set D.I}
    (pr : Rich a s → Copy a s g) (rich : Rich (comp a γ) (carry γ s)) :
    Copy (comp a γ) (carry γ s) (send h g) := by
  have links : ∀ c, ∃ i j p, a i c p ∧ γ j i false ∧ i ∈ s := by
    intro c
    obtain ⟨j,_,⟨i,p,b,ai,r,_⟩,hj⟩ := rich c
    obtain rfl := (h.respect _ _ _ r).1
    exact ⟨i,j,p,ai,r,(carry_iff h s r).mp hj⟩
  choose isrc tgt sign h₁ h₂ h₃ using links
  obtain ⟨idx,r,u,z⟩ := pr fun c ↦ ⟨_,_,h₁ c,h₃ c⟩
  have id : ∀ c, h.α (idx c) = some (tgt c) := by
    intro c
    rw [← (u _ _ _ (h₁ c) (h₃ c)).1]
    exact (h.respect _ _ _ (h₂ c)).2.1
  refine ⟨tgt,r,?_,?_⟩
  · rintro j c _ ⟨i,p,b,ai,rg,rfl⟩ hj
    obtain ⟨rfl,hij,_⟩ := h.respect _ _ _ rg
    obtain ⟨rfl,rfl⟩ := u _ _ _ ai ((carry_iff h s rg).mp hj)
    exact ⟨Option.some.inj (hij.symm.trans (id c)), Bool.xor_false _⟩
  · intro j out y
    apply sum_eq_zero
    intro i _
    split
    · next hij =>
      refine z i (fun c e ↦ out c (Option.some.inj (hij.symm.trans ?_))) _
      rw [e,id]
    · rfl

theorem redirect (h : Morph D E γ) (ha : Good a) : Good (comp a γ) := by
  obtain ⟨K,fin,S,U,w⟩ := ha
  refine ⟨K,fin,fun k ↦ carry γ (S k),?_,fun k ↦ ?_⟩
  · rintro j c _ ⟨i,p,b,ai,r,_⟩
    obtain ⟨k,hk,u⟩ := U i c p ai
    exact ⟨k,⟨i,b,r,hk⟩,fun l hl ↦ u l ((carry_iff h _ r).mp hl)⟩
  have core : ∀ s, Witness a s → Witness (comp a γ) (carry γ s) := by
    rintro s ⟨g,eq,tr,pr⟩
    refine ⟨send h g,send_sum h g eq,?_,send_copy h pr⟩
    rintro k l _ ⟨i',p',q',ai',rk,_⟩
    obtain ⟨e,te⟩ := tr i' l p' ai'
    obtain ⟨d,ed⟩ := (h.respect _ _ _ rk).2.2.2
    refine ⟨d.trans e,fun z ↦ ?_⟩
    rw [send_hit h g rk,te,carry_iff h s rk,ed,cast_cast]
  exact core _ (w k)

end
end CircuitProof
