import NeumannGap.Gap
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-! An injection from pointed two-edge paths to marked second neighbors. -/
namespace NeumannGap
open DigitTPP Finset
open Fintype (card)
variable {G I J K : Type*} [Group G] [DecidableEq G] [Fintype G]
  [Fintype I] [Fintype J] [Fintype K] {x : I → G} {y : J → G} {z : K → G}

variable [Nonempty J]

omit [Fintype G] [Fintype J] in
lemma only_missing (H : UniqueTriple x y z) (g : G) {k k' : K}
    (bound : p x z g < card I * 2)
    (hu : cell x (z k * g) ⊆ bag x z g \ bag x z 1)
    (hu' : cell x (z k' * g) ⊆ bag x z g \ bag x z 1) : k = k' := by
  by_contra ne
  have dis : Disjoint (cell x (z k * g)) (cell x (z k' * g)) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i,rfl⟩ := in_cell.mp hw
    obtain ⟨i',e⟩ := in_cell.mp hw'
    exact ne (congrArg Prod.snd (pairs H g (a₁ := (i,k)) (a₂ := (i',k')) e.symm))
  have low := card_le_card (union_subset hu hu')
  rw [card_union_of_disjoint dis, size_cell H, size_cell H] at low
  unfold p at bound
  omega

def endpoint (y : J → G) (z : K → G) (j₀ : J) (k₀ : K) (j : J) (k : K) : G :=
  (z k)⁻¹ * (y j * ((y j₀)⁻¹ * z k₀))

omit [Fintype G] [Fintype J] [Nonempty J] in
lemma missed (H : UniqueTriple x y z) {j₀ j : J} (hj : j ≠ j₀) (k₀ k : K) :
    let g := endpoint y z j₀ k₀ j k
    cell x (z k * g) ⊆ bag x z g \ bag x z 1 := by
  intro g w hw
  refine mem_sdiff.mpr ⟨cell_in _ _ _ _ hw,?_⟩
  intro hd
  obtain ⟨i,k',rfl⟩ := in_bag.mp hd
  obtain ⟨i',e⟩ := in_cell.mp hw
  dsimp only [g,endpoint] at e
  rw [mul_inv_cancel_left] at e
  exact hj (edge H 1 ((y j₀)⁻¹ * z k₀) j₀ k₀ (by group) e.symm).2.1

lemma low_cost (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K) (j₀ : J) (k₀ : K) (j : J) (k : K) :
    p x z (endpoint y z j₀ k₀ j k) < card I * 2 := by
  have h := inward H close (g := endpoint y z j₀ k₀ j k)
    (h := (y j₀)⁻¹ * z k₀) (j := j) (k := k) (by unfold endpoint; group)
  rw [seed H] at h
  omega

lemma shell [Nonempty I] (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K) :
    card K ^ 2 * (card J - 1) ≤
      ((univ.filter (fun g => p x z g + (card I * card J + card I * card K) ≤
        card G + 2*card I)).erase 1).card := by
  classical
  let L := (univ.filter (fun g => p x z g + (card I * card J + card I * card K) ≤
    card G + 2*card I)).erase 1
  have inside (j₀ : J) (k₀ : K) (j : J) (k : K) (hj : j ≠ j₀) :
      endpoint y z j₀ k₀ j k ∈ L := by
    apply mem_erase.mpr
    have h := inward_exact H (g := endpoint y z j₀ k₀ j k)
      (h := (y j₀)⁻¹ * z k₀) (j := j) (k := k) (by unfold endpoint; group)
    rw [seed H] at h
    refine ⟨?_, mem_filter.mpr ⟨mem_univ _,by omega⟩⟩
    intro e
    have t := card_le_card (missed H hj k₀ k)
    rw [size_cell H, e, sdiff_self] at t
    change card I ≤ 0 at t
    exact Nat.not_le_of_gt Fintype.card_pos t
  let f : (Σ j₀ : J, {j : J // j ≠ j₀}) × K × K → L × J :=
    fun P => (⟨_, inside P.1.1 P.2.1 P.1.2.1 P.2.2 P.1.2.2⟩, P.1.2.1)
  have finj : Function.Injective f := by
    rintro ⟨⟨j₀, j, hj⟩, k₀, k⟩ ⟨⟨r₀, r, hr⟩, s₀, s⟩ eq
    have ej : j = r := congrArg Prod.snd eq
    subst r
    have eg : endpoint y z j₀ k₀ j k = endpoint y z r₀ s₀ j s :=
      congrArg (fun w => w.1.val) eq
    have ek : k = s := only_missing H _ (low_cost H close j₀ k₀ j k)
      (missed H hj k₀ k) (by rw [eg]; exact missed H hr s₀ s)
    subst s
    unfold endpoint at eg
    have eh := mul_left_cancel (mul_left_cancel eg)
    have ep : (j₀,k₀) = (r₀,s₀) := pairs (flip (rotate H)) 1 (by simpa only [mul_one] using eh)
    simp only [Prod.mk.injEq] at ep
    obtain ⟨rfl,rfl⟩ := ep
    rfl
  have c := Fintype.card_le_of_injective f finj
  simp only [Fintype.card_prod, Fintype.card_sigma, ne_eq, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, sum_const, card_univ, Nat.nsmul_eq_mul, Fintype.card_coe] at c
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := J))
  change card J * _ ≤ card J * L.card
  convert c using 1 <;> ring

lemma second [Nonempty I] (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K) :
    1 + card K ^ 2 * (card J - 1) ≤ (M x z 2).card := by
  have d : card K ^ 2 * (card J - 1) ≤ ((M x z 2).erase 1).card := by
    apply (shell H close).trans
    apply card_le_card
    intro g hg
    obtain ⟨hne,hg'⟩ := mem_erase.mp hg
    have b := (mem_filter.mp hg').2
    exact mem_erase.mpr ⟨hne,mem_M.mpr (by omega)⟩
  have a : (1 : G) ∈ M x z 2 := by simp [p]
  have b := card_erase_add_one a
  omega

theorem cubic [Nonempty I] (H : UniqueTriple x y z)
    (close : card G < card I * card J + card I * card K) :
    1 + card K ^ 2 * (card J - 1) ≤ card G :=
  (second H close).trans (card_le_univ _)

end NeumannGap
