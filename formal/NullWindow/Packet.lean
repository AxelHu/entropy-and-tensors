import NullWindow.Spaces
import NullWindow.Selector

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] {j b : ℕ}

def packetLoss (H : Fin j → Planes K V a) :=
  mass (fun i => (H i).val) univ

omit [FiniteDimensional K V] in
lemma loss_eq (H : Fin j → Planes K V a) :
    packetLoss H = j*a - finrank K ↥(univ.sup (fun i => (H i).val) : Submodule K V) := by
  simp only [packetLoss,mass,(fun i => (H i).property),sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]

lemma packet_cover (H : Fin j → Planes K V a) (hb : b ≤ packetLoss H)
    (hd : d+b=j*a) (hn : d ≤ finrank K V) :
    ∃ S : Planes K V d, ∀ i, (H i).val ≤ S.val := by
  rw [loss_eq] at hb
  have ha : finrank K ↥(univ.sup (fun i => (H i).val) : Submodule K V) ≤ j*a := by
    have h := rank_union (fun i => (H i).val) univ
    simpa only [(fun i => (H i).property),sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using h
  obtain ⟨B,hB,he⟩ := extend_subspace _ (show
    finrank K ↥(univ.sup (fun i => (H i).val) : Submodule K V) ≤ d by omega) hn
  exact ⟨⟨B,he⟩,fun i => (Finset.le_sup (f := fun i => (H i).val) (mem_univ i)).trans hB⟩

variable [Finite K]

lemma packet_bound (ha : a ≤ d) (hd : d+b=j*a) (hn : d ≤ finrank K V) :
    Nat.card {H : Fin j → Planes K V a // b ≤ packetLoss H} ≤
    Nat.card K ^ ((finrank K V-d)*d+d+((d-a)*a+a)*j) := by
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) := Finite.of_injective _ (SetLike.coe_injective :
    Injective (SetLike.coe : Submodule K V → Set V))
  let E (S : Planes K V d) := {H : Planes K V a // H.val ≤ S.val}
  have h1 : Nat.card (Planes K V d) ≤ Nat.card K ^ ((finrank K V-d)*d+d) := by
    simpa using upper_spaces (K := K) (V := V) (a := d) (I := Planes K V d)
      Subtype.val ⊤ Subtype.val_injective (fun _ => le_top)
      (fun i => i.property) (by simpa)
  have h2 (S : Planes K V d) : Nat.card (E S) ≤ Nat.card K ^ ((d-a)*a+a) := by
    have he := upper_spaces (I := E S) (a := a) (fun x => x.val.val) S.val
      (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun x => x.property)
      (fun x => x.val.property) (by rw [S.property];exact ha)
    rwa [S.property] at he
  have h3 (S : Planes K V d) :
      Nat.card (Fin j → E S) ≤ Nat.card K ^ (((d-a)*a+a)*j) := by
    rw [Nat.card_fun,Nat.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (h2 S) j
  rw [pow_add]
  refine le_trans (cover (B := fun S => Fin j → E S)
    (fun H : Fin j → Planes K V a => b ≤ packetLoss H)
    (fun _ v i => (v i).val) _ h3 ?_) (Nat.mul_le_mul_right _ h1)
  intro H hH
  obtain ⟨S,hS⟩ := packet_cover H hH hd hn
  exact ⟨S, fun i => ⟨H i,hS i⟩,rfl⟩


end NullWindow
end
