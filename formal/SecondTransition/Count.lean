import SecondTransition.Few
import NullWindow.DisjointRank

noncomputable section
namespace SecondTransition
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z] {ι : Type} {a b c d E n g h t : ℕ}
variable {F P T : Submodule K V} {R L M : Submodule K W} {A : Submodule K Z}

variable [Finite K] [FiniteDimensional K V]
  {s : Finset (Submodule K V)} {u f : ℕ}

theorem count_cover (hv : finrank K V = d + u + c) (ht : finrank K T = d + f)
    (hd : ∀ P ∈ s, finrank K P = d + u) (hr : ∀ P ∈ s, residue T P ≤ u) :
    #s ≤ Nat.card K ^ ((f+1)*d + c*(u+1)) := by
  have hex : ∀ P : Submodule K V, ∃ Q : Submodule K V,
      P ∈ s → Q ≤ P ⊓ T ∧ finrank K Q = d := by
    intro P
    by_cases hp : P ∈ s
    · have h := hr P hp
      unfold residue at h
      obtain ⟨Q,hq⟩ := inner_space (P ⊓ T) (u := d) (by have := hd P hp; omega)
      exact ⟨Q, fun _ => hq⟩
    · exact ⟨⊥, fun he => (hp he).elim⟩
  choose X hX using hex
  have hq : ∀ Q ∈ s.image X, Q ≤ T ∧ finrank K Q = d := by
    intro Q hQ
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hQ
    exact ⟨(hX P hp).1.trans inf_le_right, (hX P hp).2⟩
  have h₀ := upper_spaces (fun Q : ↥(s.image X) => Q.val) T Subtype.val_injective
    (fun Q => (hq _ Q.property).1) (fun Q => (hq _ Q.property).2) (by omega)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe,ht,Nat.add_sub_cancel_left] at h₀
  rw [show (f+1)*d+c*(u+1)=c*(u+1)+(f*d+d) by ring,pow_add]
  refine le_trans (card_le_mul_card_image_of_maps_to (f := X) (s := s) (t := s.image X)
    (fun _ hp => mem_image_of_mem X hp) (Nat.card K ^ (c*(u+1))) ?_)
    (Nat.mul_le_mul_left _ h₀)
  intro Q hQ
  have h1 : cod Q = c + u := by
    have := (hq Q hQ).2
    have := cod_add Q
    omega
  have h2 := kernel_bound (A := Q) (d := c)
    (fun P : ↥(s.filter fun P => X P = Q) => P.val) Subtype.val_injective
    (fun P => by
      obtain ⟨hp,he⟩ := mem_filter.mp P.property
      exact he.ge.trans ((hX P.val hp).1.trans inf_le_left))
    (fun P => by
      have h3 := hd P.val (mem_filter.mp P.property).1
      have := cod_add P.val
      change cod P.val = c
      omega)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,h1] at h2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.card_pos (α := K)) (c*c))
  rw [← pow_add,show c*(u+1)+c*c=(c+u)*c+c by ring]
  exact h2


end SecondTransition
end
