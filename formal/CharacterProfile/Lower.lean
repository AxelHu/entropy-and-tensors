import CharacterProfile.Pad

/-! Matching inside a commutator table gives a large TPP triple in the
original group. The polynomial loss depends only on the size of the layer. -/
noncomputable section
namespace CharacterProfile
open QuadraticTPP Subgroup DigitTPP Flat
open scoped Classical commutatorElement
universe u
variable {G : Type u} {L : Type*} [Group G] [Finite G] [Finite L] (s : Layer G)

def attains (G : Type u) [Group G] (l d : ℕ) :=
  ∃ (I J : Type u) (K : Type) (_ : Finite I) (_ : Finite J) (_ : Finite K)
    (x : I → G) (y : J → G) (z : K → G),
    UniqueTriple x y z ∧ Nat.card G * l ≤ d * (Nat.card I * Nat.card J * Nat.card K)

lemma combine_count (g l a b w r q u v k : ℕ)
    (cg : g ≤ a*b*w*r) (cu : a ≤ q*u) (cv : b ≤ q*v) (ck : l ≤ q*k) :
    g*l ≤ w*q^3*(u*r*v*k) := by
  refine (Nat.mul_le_mul (cg.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul cu cv)))) ck).trans_eq ?_
  ring

theorem lower {Q : ℕ} (f : Circle → Fin Q) (pos : 0 < Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    (x y : L → G) (cx : ∀ i j, x i * x j = x j * x i)
    (cy : ∀ i j, y i * y j = y j * y i)
    (good : ∀ i j, i ≠ j → ⁅x i * (x j)⁻¹,y j⁆ ≠ 1)
    (n : ℕ) (budget : 2^n * Nat.card s.W < 3^n) :
    attains G (Nat.card L) (Nat.card s.W * (Q^n)^3) := by
  let X := closure (Set.range x)
  let Y := closure (Set.range y)
  letI : CommGroup X := closureCommGroupOfComm (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;exact cx i j)
  letI : CommGroup Y := closureCommGroupOfComm (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩;exact cy i j)
  let a : L → X := fun i => ⟨_,subset_closure ⟨i,rfl⟩⟩
  let b : L → Y := fun i => ⟨_,subset_closure ⟨i,rfl⟩⟩
  letI : Fintype s.W := Fintype.ofFinite s.W
  let D := Finset.univ.image (Subtype.val : s.W → G)
  have hD : D.card = Nat.card s.W := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_univ,Nat.card_eq_fintype_card]
  have h (i j : L) (ne : i ≠ j) :
      mistake X.subtype Y.subtype (a i) (a j) (b j) ∈ D ∧
      mistake X.subtype Y.subtype (a i) (a j) (b j) ≠ 1 :=
    ⟨Finset.mem_image.mpr ⟨⟨_,s.lo _ _⟩,Finset.mem_univ _,rfl⟩,good i j ne⟩
  obtain ⟨U,V,W,cu,cv,cw,t⟩ := transfer X.subtype Y.subtype f pos close id (second X Y) a b
    (unique X Y) D h n (hD.symm ▸ budget)
  have hx : X ≤ host s X Y := le_sup_left
  have hy : Y ≤ host s X Y := le_sup_left.trans le_sup_right
  have p := enlarge (H := host s X Y) (fun i : U => hx i.val.property)
    (fun j : V => hy (second X Y j.val).property)
    (fun k : W => (host s X Y).mul_mem (hy (b k.val).property) (hx (a k.val).property)) t
  letI : Fintype W := Fintype.ofFinite W
  let e := Fintype.equivFinOfCardEq (α:=W) (n:=Nat.card W) (by rw [Nat.card_eq_fintype_card])
  refine ⟨U × extra s X Y,V,Fin (Nat.card W),inferInstance,inferInstance,inferInstance,
    (fun t => t.1.val.val * t.2.out),(fun j => (second X Y j.val).val),fun k => y (e.symm k).val * x (e.symm k).val,?_,?_⟩
  · intro i i' j j' k k' he
    obtain ⟨h₁,h₂,h₃⟩ := p i i' j j' (e.symm k) (e.symm k') he
    exact ⟨h₁,h₂,e.symm.injective h₃⟩
  · rw [Nat.card_prod,Nat.card_fin]
    exact combine_count _ _ _ _ _ _ _ _ _ _ (coverage s X Y) cu cv cw

end CharacterProfile
