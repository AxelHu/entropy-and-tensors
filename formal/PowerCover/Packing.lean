import PowerCover.Index
import PowerCover.Axis

/-! An explicit near-extremizer in each quotient. -/
noncomputable section
namespace PowerCover.Axis
variable {V A : Type*} [Group V] [Group A]

abbrev Label (A V : Type*) [One A] [One V] := A × Word A V
abbrev Room (A V : Type*) := Block V ≀ᵣ A

def put (f : Word A V → A → Block V) (s : Label A V) : Room A V := ⟨f s.2,s.1⟩

theorem packing [DecidableEq A] :
    UniqueTriple (put (X (A:=A) (V:=V))) (put Y) (put Z) := by
  rintro ⟨i,x⟩ ⟨i',x'⟩ ⟨j,y⟩ ⟨j',y'⟩ ⟨k,z⟩ ⟨k',z'⟩ h
  obtain ⟨e,u⟩ := frames _ _ _ _ _ _ h
  let a := i * i'⁻¹
  let b := a * (j * j'⁻¹)
  change b * (k * k'⁻¹) = 1 at e
  change ∀ t, C x x' y y' z z' t (a⁻¹*t) (b⁻¹*t) = 1 at u
  obtain ⟨ha,hb⟩ := align _ _ u
  have ei := mul_inv_eq_one.mp ha
  have ej : j = j' := by
    change a * (j*j'⁻¹) = 1 at hb
    rwa [ha,one_mul,mul_inv_eq_one] at hb
  have ek : k = k' := by rwa [hb,one_mul,mul_inv_eq_one] at e
  simp only [ha,hb,inv_one,one_mul] at u
  obtain ⟨ex,ey,ez⟩ := decode u
  exact ⟨Prod.ext ei ex,Prod.ext ej ey,Prod.ext ek ez⟩

lemma count_nonunit (B : Type*) [One B] [Finite B] :
    Nat.card (Nonunit B) = Nat.card B - 1 := by
  classical
  letI := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype_compl (fun b : B => b = 1)).trans (by simp)

theorem count_label (A V : Type*) [One A] [One V] [Finite A] [Finite V] :
    Nat.card (Label A V) = Nat.card A * (Nat.card V * (Nat.card V - 1) ^ (Nat.card A - 1)) := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fun,count_nonunit,count_nonunit]

theorem count_room (A V : Type*) [Finite A] :
    Nat.card (Room A V) = (Nat.card V ^ 3) ^ Nat.card A * Nat.card A := by
  rw [RegularWreathProduct.card,Nat.card_prod,Nat.card_prod]
  ring

theorem quiet (A V : Type*) [Group A] [CommGroup V] : Quiet (proj (Block V) A) := by
  intro x y hx hy
  change x.right = 1 at hx
  change y.right = 1 at hy
  apply RegularWreathProduct.ext
  · simp [hx,hy,mul_comm]
  · simp [hx,hy]

end PowerCover.Axis
