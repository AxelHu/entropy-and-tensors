import NullWindow.Packet

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] [Finite K] {j b l : ℕ}

lemma packet_one (ha : a ≤ d) (hd : d+b=j*a) (hn : d ≤ finrank K V) :
    Nat.card {H : Fin j → Planes K V a // b ≤ packetLoss H} *
    Nat.card K ^ ((finrank K V-d)*b) ≤
    Nat.card (Fin j → Planes K V a) * Nat.card K ^ (2*(j*a)) := by
  have h1 := packet_bound (K := K) (V := V) ha hd hn
  have h2 := lower_spaces (K := K) (V := V)
    (show finrank K V = a + (finrank K V-a) by omega)
  rw [Nat.card_fun,Nat.card_fin]
  apply (Nat.mul_le_mul_right _ h1).trans
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2 j))
  rw [←pow_mul,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right Nat.card_pos
  rw [show finrank K V - a = (finrank K V-d) + (d-a) by omega]
  calc
    _ = (finrank K V - d)*(d+b) + (d-a)*(j*a) + (d+j*a) := by ring
    _ ≤ (finrank K V - d)*(j*a) + (d-a)*(j*a) + (j*a+j*a) := by rw [hd];omega
    _ = _ := by ring

/-- Number of independent packets whose minimum defect is at least b.
The extra 2ja in the exponent avoids sharp Gaussian constants. -/
theorem packet_tail (ha : a ≤ d) (hd : d+b=j*a) (hn : d ≤ finrank K V)
    {S : Type} (F : S → Fin l → Fin j → Planes K V a) (hi : Injective F)
    (hb : ∀ x i, b ≤ packetLoss (F x i)) :
    Nat.card S * Nat.card K ^ (((finrank K V-d)*b)*l) ≤
    Nat.card (Fin l → Fin j → Planes K V a) * Nat.card K ^ (2*(j*a)*l) := by
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective _ (SetLike.coe_injective :
    Injective (SetLike.coe : Submodule K V → Set V))
  let R := {H : Fin j → Planes K V a // b ≤ packetLoss H}
  let f (x : S) (i : Fin l) : R := ⟨F x i,hb x i⟩
  have h : Injective f :=
    fun _ _ e => hi (funext fun i => congrArg Subtype.val (congrFun e i))
  have hc := Nat.card_le_card_of_injective f h
  rw [Nat.card_fun,Nat.card_fin] at hc ⊢
  rw [pow_mul _ _ l,pow_mul _ (2*(j*a)) l,←mul_pow]
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (packet_one ha hd hn) l


end NullWindow
end
