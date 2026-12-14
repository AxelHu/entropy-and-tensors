import NeumannGap.Boundary
import Mathlib.GroupTheory.PGroup

/-! Eliminating the two exceptional parameter sets without enumeration. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

omit [DecidableEq G] in
lemma exclude25 (H : UniqueTriple x y z) (h : card G = 25) :
    card I * card J * card K ≤ 25 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := 5)
    (by rw [Nat.card_eq_fintype_card, h]; decide)
  let f : (I × J) × K → G := fun p => x p.1.1 * y p.1.2 * z p.2
  have t : Function.Injective f := by
    rintro ⟨⟨i,j⟩,k⟩ ⟨⟨u,v⟩,w⟩ e
    change x i * y j * z k = x u * y v * z w at e
    have he : x i * (x u)⁻¹ * (y j * (y v)⁻¹) * (z k * (z w)⁻¹) = 1 := by
      calc
        _ = x i * y j * z k * (x u * y v * z w)⁻¹ := by simp only [mul_inv_rev]; ac_rfl
        _ = 1 := by rw [e, mul_inv_cancel]
    obtain ⟨rfl,rfl,rfl⟩ := H _ _ _ _ _ _ he
    rfl
  simpa only [Fintype.card_prod,h] using Fintype.card_le_of_injective f t

omit [DecidableEq G] in
private lemma square (h : card G = 21) {g : G} (ne : g ≠ 1) : g^2 ≠ 1 := by
  intro e
  have a : orderOf g ∣ 21 := h ▸ orderOf_dvd_card
  have b : orderOf g ∣ 1 := Nat.dvd_gcd a (orderOf_dvd_of_pow_eq_one e)
  exact ne (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one b))

omit [DecidableEq G] in
lemma exclude21 [Nonempty I] [Nonempty J] (H : UniqueTriple x y z) (h : card G = 21)
    (a : card I = 4) (b : card J = 3) (c : card K = 3) : False := by
  classical
  have close : card G < card I * card J + card I * card K := by rw [h,a,b,c]; decide
  let L := (univ.filter (fun g => p x z g + (card I * card J + card I * card K) ≤
    card G + 2*card I)).erase 1
  have low : 18 ≤ L.card := by
    have t := shell H close
    rw [b,c] at t
    unfold L
    rw [b,c]
    exact t
  have tot := total_loss H
  rw [h,a,c] at tot
  let f := fun g => p x z g + (if g = 1 then 9 else 0) + (if g ∈ L then 4 else 0)
  have bound : ∀ g ∈ (univ : Finset G), f g ≤ 9 := by
    intro g _
    by_cases ne : g = 1
    · simp [f,ne,p,L]
    by_cases lg : g ∈ L
    · have t := (mem_filter.mp (mem_erase.mp lg).2).2
      rw [h,a,b,c] at t
      simp only [f,if_pos lg,if_neg ne]
      omega
    · have t := ceiling H g
      rw [h,a,c] at t
      simp only [f,if_neg lg,if_neg ne]
      omega
  have eq : ∑ g, f g = ∑ _ : G, 9 := by
    apply le_antisymm (sum_le_sum bound)
    unfold f
    rw [sum_add_distrib,sum_add_distrib,tot,Fintype.sum_ite_eq',sum_ite_mem,univ_inter,
      sum_const,sum_const,card_univ,h,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul]
    omega
  have cases (g : G) (ne : g ≠ 1) : p x z g = 5 ∨ p x z g = 9 := by
    have t := (sum_eq_sum_iff_of_le bound).mp eq g (mem_univ g)
    unfold f at t
    rw [if_neg ne] at t
    split at t <;> omega
  have small (g : G) : p x z g ≤ 5 := by
    by_cases ne : g = 1
    · simp [p,ne]
    have t := doubling H g
    rw [h] at t
    have y₁ := cases g ne
    have y₂ := cases (g^2) (square h ne)
    omega
  have last : (∑ g, p x z g) ≤ ∑ _ : G, 5 := sum_le_sum fun g _ => small g
  rw [tot,sum_const,card_univ,h,Nat.nsmul_eq_mul] at last
  omega

end NeumannGap
