import DigitTPP.Bound

/-! A short example of order 220. -/
noncomputable section
namespace DigitTPP.Compact
open SemidirectProduct

def twist : Cyc 2 →* ZMod 110 where
  toFun t := (21 : ZMod 110)^t.toAdd.val
  map_one' := by simp
  map_mul' := by
    intro t u
    change (21 : ZMod 110)^(t.toAdd+u.toAdd).val = _
    rw [ZMod.val_add,← pow_add]
    exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (show (21 : ZMod 110)^2=1 by decide)

abbrev G := Cyc 110 ⋊[action twist] Cyc 2

def put (v : ℤ) (i : Cyc 2) : G := ⟨Multiplicative.ofAdd v,i⟩
def X (p : Cyc 2 × Fin 5) := put p.2.val p.1
def Y (p : Cyc 2 × Fin 4) := put (21*p.2.val-2) p.1
def Z (p : Cyc 2 × Fin 2) := put (5*p.2.val-6) p.1

lemma split_twist (t : Cyc 2) :
    (twist t = ((1 : ℤ) : ZMod 110) ∧ t = 1) ∨
    twist t = ((21 : ℤ) : ZMod 110) := by
  have a := ZMod.val_lt t.toAdd
  change ((21 : ZMod 110)^t.toAdd.val = _ ∧ _) ∨ (21 : ZMod 110)^t.toAdd.val = _
  have u : t.toAdd.val = 0 ∨ t.toAdd.val = 1 := by omega
  rcases u with e | e
  · left
    exact ⟨by simp [e],show t.toAdd = 0 from ZMod.val_injective _ (by simpa using e)⟩
  · right;rw [e,pow_one];decide

lemma short (i i' : Fin 5) (j j' : Fin 4) (k k' : Fin 2) (α β : ℤ)
    (a : α = 1 ∨ α = 21) (b : β = 1 ∨ β = 21)
    (e : (110 : ℤ) ∣ i.val - α*i'.val + α*(21*j.val-2) - β*(21*j'.val-2) +
       β*(5*k.val-6) - (5*k'.val-6)) :
    α = 1 ∧ β = 1 ∧ i = i' ∧ j = j' ∧ k = k' := by
  obtain ⟨n,he⟩ := e
  rcases a with rfl | rfl <;> rcases b with rfl | rfl
  · have : n = 0 := by omega
    have : (j.val:ℤ)-j'.val = 0 := by omega
    have : (k.val:ℤ)-k'.val = 0 := by omega
    omega
  · have : 0 < 110*(n+4*j'.val-k.val+1) ∧ 110*(n+4*j'.val-k.val+1) < 110 := by omega
    omega
  · have : 110*(n-4*j.val) < 0 ∧ -220 < 110*(n-4*j.val) := by omega
    have : 63 < 21*((i'.val:ℤ)+j'.val) ∧ 21*((i'.val:ℤ)+j'.val) < 84 := by omega
    omega
  · have : -110 < 110*(n-4*j.val+4*j'.val-k.val+1) ∧ 110*(n-4*j.val+4*j'.val-k.val+1) < 0 := by omega
    omega

lemma represent (u : Cyc 2) :
    ∃ α : ℤ, twist u = (α : ZMod 110) ∧ (α = 1 ∨ α = 21) ∧ (α = 1 → u = 1) := by
  rcases split_twist u with ⟨a,b⟩|c
  · exact ⟨1,a,Or.inl rfl,fun _ => b⟩
  · exact ⟨21,c,Or.inr rfl,by omega⟩

theorem example220 : UniqueTriple X Y Z := by
  rintro ⟨u,i⟩ ⟨u',i'⟩ ⟨v,j⟩ ⟨v',j'⟩ ⟨w,k⟩ ⟨w',k'⟩ h
  obtain ⟨e,f⟩ := whole _ _ _ _ _ _ h
  let a := u*u'⁻¹
  let b := a*(v*v'⁻¹)
  change b*(w*w'⁻¹) = 1 at e
  change ((i.val:ℤ) : ZMod 110) - twist a * ((i'.val:ℤ) : ZMod 110) +
    twist a * ((21*j.val-2 : ℤ) : ZMod 110) - twist b * ((21*j'.val-2 : ℤ) : ZMod 110) +
    twist b * ((5*k.val-6 : ℤ) : ZMod 110) - ((5*k'.val-6 : ℤ) : ZMod 110) = 0 at f
  obtain ⟨α,hα,dα,tα⟩ := represent a
  obtain ⟨β,hβ,dβ,tβ⟩ := represent b
  rw [hα,hβ] at f
  obtain ⟨ea,eb,hi,hj,hk⟩ := short i i' j j' k k' α β dα dβ (by
    rw [show (110 : ℤ) = ((110 : ℕ) : ℤ) from rfl,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_mul,Int.cast_sub,Int.cast_add]
    simpa only [Int.cast_mul,Int.cast_sub,Int.cast_add] using f)
  have e₁ := tα ea
  have e₂ := tβ eb
  have eu := mul_inv_eq_one.mp e₁
  have ev : v=v' := by
    change a*(v*v'⁻¹)=1 at e₂
    rwa [e₁,one_mul,mul_inv_eq_one] at e₂
  have ew : w=w' := by rwa [e₂,one_mul,mul_inv_eq_one] at e
  exact ⟨Prod.ext eu hi,Prod.ext ev hj,Prod.ext ew hk⟩

theorem count220 :
    Nat.card G = 220 ∧ IsCyclic (rightHom (φ:=action twist)).ker ∧
    4*Nat.card G < 3*Nat.card (Cyc 2 × Fin 5)*Nat.card (Cyc 2 × Fin 4)*Nat.card (Cyc 2 × Fin 2) := by
  have e : Nat.card G = 220 := by rw [Nat.card_congr equivProd,Nat.card_prod,cyc_card,cyc_card]
  refine ⟨e,?_,?_⟩
  · rw [← range_inl_eq_ker_rightHom]
    letI := cyc_isCyclic 110
    exact isCyclic_of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  · simp only [e,Nat.card_prod,cyc_card,Nat.card_fin]
    decide

end DigitTPP.Compact
