import CharacterProfile.Flatten
import MatchTPP.Reduction

/-! Density transfer does not need a split central extension. -/
noncomputable section
namespace CharacterProfile.Flat
open DigitTPP MatchTPP
open scoped Classical
variable {G X Y : Type*} [Group G] [CommGroup X] [CommGroup Y]
variable [Finite X] [Finite Y] (P : X →* G) (R : Y →* G)
variable {I J L : Type*} [Finite I] [Finite J] [Finite L]

def Block (a : I → X) (b : J → Y) (x : L → X) (y : L → Y) (Q : ℕ) :=
  ∃ (U : Set I) (V : Set J) (W : Set L),
    Nat.card I ≤ Q * Nat.card U ∧ Nat.card J ≤ Q * Nat.card V ∧ Nat.card L ≤ Q * Nat.card W ∧
    UniqueTriple (fun i : U => P (a i.val)) (fun j : V => R (b j.val))
      (fun k : W => R (y k.val)*P (x k.val))

theorem transfer {Q : ℕ} (f : Circle → Fin Q) (pos : 0 < Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    (a : I → X) (b : J → Y) (x : L → X) (y : L → Y)
    (unique : ∀ i i' j j', P (a i) * (P (a i'))⁻¹ * (R (b j) * (R (b j'))⁻¹) = 1 →
      i = i' ∧ j = j')
    (D : Finset G) (m : ∀ k k', k ≠ k' → mistake P R (x k) (x k') (y k') ∈ D ∧
      mistake P R (x k) (x k') (y k') ≠ 1)
    (n : ℕ) (budget : 2^n * D.card < 3^n) :
    Block P R a b x y (Q^n) := by
  obtain ⟨S,sc,nz,mv⟩ := targets P R D
  obtain ⟨F,hF⟩ := boxes f close n S nz (lt_of_le_of_lt (Nat.mul_le_mul_left _ sc) budget)
  letI : NeZero (Q^n) := ⟨(pow_pos pos _).ne'⟩
  let u := fun i => F (φ P R (a i,1))
  let v := fun j => F (φ P R (1,b j))
  let w := fun k => F (φ P R (x k,y k))
  obtain ⟨c,hc⟩ := largest u
  obtain ⟨d,hd⟩ := largest v
  obtain ⟨e,he⟩ := largest w
  rw [Nat.card_fin] at hc hd he
  refine ⟨{i|u i=c},{j|v j=d},{k|w k=e},hc,hd,he,?_⟩
  intro i i' j j' k k' h
  have kk : k = k' := by
    by_contra ne
    obtain ⟨t,ht,err⟩ := error P R _ _ _ _ _ _ _ _ h
    obtain ⟨a₁,a₂⟩ := m k.val k'.val (fun k₀ => ne (Subtype.ext k₀))
    rw [← err] at a₁ a₂
    have mem := mv t a₁ a₂
    rw [ht] at mem
    exact hF _ _ _ _ _ _ ((show u i.val = c from i.property).trans i'.property.symm)
      ((show v j.val = d from j.property).trans j'.property.symm)
      ((show w k.val = e from k.property).trans k'.property.symm) mem
  subst k'
  rw [mul_inv_cancel,mul_one] at h
  obtain ⟨hi,hj⟩ := unique _ _ _ _ h
  exact ⟨Subtype.ext hi,Subtype.ext hj,rfl⟩

end CharacterProfile.Flat
