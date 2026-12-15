import NullWindow.PacketTail
import NullWindow.Defect

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] {j b l m : ℕ}

abbrev Sample (K V : Type) [Field K] [AddCommGroup V] [Module K V] (a j l : ℕ) :=
  Fin l → Fin j → Planes K V a

abbrev Family (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  Finset (Submodule K V)

def fee (m j a n k : ℕ) := m*j*(a+j*(j*a))*n.choose k

def prize (m n k : ℕ) (s : Family K V) :=
  m*(n.choose (k+2) - volume s (k+2))

structure Realizes (F : Sample K V a j l) (s : Family K V) (r n : ℕ) : Prop where
  equal : uniform s r
  spans : width s = n
  chosen : ∀ i : Fin l, ∀ p : Fin j, (F i p).val ∈ s

lemma loss_upper (hj : 0 < j) (H : Fin j → Planes K V a) :
    packetLoss H + a ≤ j*a := by
  have he : a ≤ finrank K ↥(univ.sup (fun i => (H i).val) : Submodule K V) :=
    (H ⟨0,hj⟩).property.ge.trans
      (Submodule.finrank_mono (Finset.le_sup (f := fun i => (H i).val) (mem_univ (⟨0,hj⟩ : Fin j))))
  have ha : a ≤ j*a := Nat.le_mul_of_pos_left _ hj
  rw [loss_eq]
  omega

lemma defect_reward {F : Sample K V a j l} {s : Family K V}
    (hn : finrank K V = n) (ha : n = r+a) (hj : j = k+3)
    (hs : Realizes F s r n) (i : Fin l) (m : ℕ) :
    prize m n k s ≤ packetLoss (F i) * fee m j a n k := by
  let H := fun p => (F i p).val
  have hu : univ.image H ⊆ s := by
    intro A hA
    obtain ⟨p,_,rfl⟩ := mem_image.mp hA
    exact hs.chosen i p
  have h1 := sample_defect (h := k) hs.equal hs.spans hn ha H hu
    (by rw [card_univ,Fintype.card_fin];omega)
    (show univ.card * mass H univ ≤ j*packetLoss (F i) by
      rw [card_univ,Fintype.card_fin];exact le_rfl)
  have h2 := loss_upper (by omega : 0 < j) (F i)
  have h3 : n.choose (k+2) - volume s (k+2) ≤
      j * packetLoss (F i) * (a + j * packetLoss (F i)) * n.choose k := by omega
  have h4 := Nat.mul_le_mul_right (n.choose k)
    (Nat.mul_le_mul_left (j * packetLoss (F i))
      (Nat.add_le_add_left (Nat.mul_le_mul_left j (show packetLoss (F i) ≤ j*a by omega)) a))
  unfold prize fee
  refine (Nat.mul_le_mul_left m (h3.trans h4)).trans ?_
  exact le_of_eq (by ring)


end NullWindow
end
