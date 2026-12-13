import LocalTriple.Products

/-! # A large prime divisor forces a wide factorization, except in a p-group -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

lemma normalizes_only (n : ¬ Wide K) (P : Sylow p K) (a : 4 ≤ Nat.card (P : Subgroup K)) :
    normalizer (P : Set K) ≤ (P : Subgroup K) := by
  let N := normalizer (P : Set K)
  let Z := (P : Subgroup K).subgroupOf N
  have h : (P : Subgroup K) ≤ N := le_normalizer
  have sz : Nat.card Z = Nat.card (P : Subgroup K) := within_of_le h
  haveI : Z.Normal := normal_subgroupOf_of_le_normalizer (le_refl N)
  have n' : ¬ Wide N := fun w => n (wide_map N.subtype_injective w)
  have c : Nat.Coprime (Nat.card Z) Z.index := by
    rw [sz]
    exact Nat.Coprime.of_dvd_right (relIndex_dvd_index_of_le h) P.card_coprime_index
  have f := no_extra n' (a.trans_eq sz.symm) c
  exact relIndex_eq_one.mp (index_eq_one.mpr f)

lemma comm_odd (n : ¬ Wide K) (hp : IsPGroup p K) (p₀ : p ≠ 2) (x y : K) : Commute x y := by
  by_cases hx : zpowers x ≤ zpowers y
  · obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (hx (mem_zpowers x))
    exact (Commute.refl y).zpow_left k
  by_cases hy : zpowers y ≤ zpowers x
  · obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp (hy (mem_zpowers y))
    exact (Commute.refl x).zpow_right k
  exact (p₀ (incomparable hp n hx hy).1).elim

lemma large_prime (n : ¬ Wide K) (d : p ∣ Nat.card K) (hp : 5 ≤ p) :
    IsPGroup p K := by
  let P : Sylow p K := Classical.arbitrary _
  let L := (P : Subgroup K)
  have a : 5 ≤ Nat.card L := hp.trans (Nat.le_of_dvd Nat.card_pos (P.dvd_card_of_dvd_card d))
  have cn : normalizer (P : Set K) ≤ centralizer (P : Set K) := by
    intro y hy
    apply mem_centralizer_iff.mpr
    intro x hx
    have hy' : y ∈ L := normalizes_only n P (le_trans (by decide : 4 ≤ 5) a) hy
    have n' : ¬ Wide L := fun w => n (wide_map L.subtype_injective w)
    exact congrArg (fun t : L => t.val)
      (comm_odd n' P.isPGroup' (by omega) ⟨x,hx⟩ ⟨y,hy'⟩).eq
  let H := (MonoidHom.transferSylow P cn).ker
  have c : H.IsComplement' L := MonoidHom.ker_transferSylow_isComplement' P cn
  have eq : Nat.card L = Nat.card K := by
    by_contra h
    have b : 2 ≤ Nat.card H := c.index_eq_card ▸ large_index (mt L.card_eq_iff_eq_top.mpr h)
    have he : Nat.card (⊤ : Subgroup K) = Nat.card H * Nat.card L := card_top.trans c.card_mul.symm
    have he' : Nat.card (H ⊓ L : Subgroup K) = 1 := by rw [c.disjoint.eq_bot];simp
    have bad := small_product n le_top le_top b (by omega : 2 ≤ Nat.card L) he' he
    omega
  obtain ⟨k,e⟩ := IsPGroup.iff_card.mp P.isPGroup'
  exact IsPGroup.of_card (eq.symm.trans e)

end LocalTriple
