import SecretForcing.Cosets
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# A central symbol in each nontrivial quotient

The natural group lift needs neither an elementary-abelian quotient
of the whole group nor a splitting of a central extension.
-/
namespace SecretForcing.Group
open Subgroup
variable {Q : Type*} [Group Q] {p : ℕ}
abbrev Key (p : ℕ) := Multiplicative (ZMod p)

lemma card_key (p : ℕ) : Nat.card (Key p) = p := Nat.card_zmod p

structure Pin (p : ℕ) (Q : Type*) [Group Q] where
  put : Key p →* Q
  central : put.range ≤ center Q
  faithful : Nontrivial Q → Function.Injective put

theorem exists_pin [Fact p.Prime] [Finite Q] (hq : IsPGroup p Q) : Nonempty (Pin p Q) := by
  classical
  by_cases h : Nontrivial Q
  · haveI := hq.center_nontrivial
    obtain ⟨n,hn,hcard⟩ := (hq.to_subgroup _).nontrivial_iff_card.mp
      (inferInstance : Nontrivial (center Q))
    letI := Fintype.ofFinite (center Q)
    rw [Nat.card_eq_fintype_card] at hcard
    obtain ⟨a,ha⟩ := exists_prime_orderOf_dvd_card (G := center Q) p
      (by rw [hcard]; exact dvd_pow_self p hn.ne')
    let B := zpowers (a : Q)
    have hb : Nat.card B = p := by
      rw [Nat.card_zpowers,Subgroup.orderOf_coe,ha]
    let e : Key p ≃* B := mulEquivOfPrimeCardEq (card_key p) hb
    refine ⟨⟨B.subtype.comp e.toMonoidHom,?_,fun _ => ?_⟩⟩
    · rintro _ ⟨i,rfl⟩
      exact (show B ≤ center Q from zpowers_le.mpr a.property) (e i).property
    · exact Subtype.val_injective.comp e.injective
  · refine ⟨⟨1,?_,fun h' => (h h').elim⟩⟩
    rintro _ ⟨x,rfl⟩
    exact (center Q).one_mem

lemma Pin.normal (e : Pin p Q) : e.put.range.Normal := by
  constructor
  intro n hn g
  rw [mem_center_iff.mp (e.central hn) g,mul_inv_cancel_right]
  exact hn

lemma Pin.card (e : Pin p Q) (hq : Nontrivial Q) : Nat.card e.put.range = p := by
  have hi := e.faithful hq
  let f : Key p ≃ e.put.range := Equiv.ofBijective e.put.rangeRestrict
    ⟨fun _ _ h => hi (congrArg Subtype.val h), e.put.rangeRestrict_surjective⟩
  exact (Nat.card_congr f.symm).trans (card_key p)

variable {G : Type*} [Group G]

def twist (q : G →* Q) (e : Pin p Q) : G × Key p →* Q where
  toFun x := q x.1 * e.put x.2
  map_one' := by simp
  map_mul' x y := by
    have c := mem_center_iff.mp (e.central (show e.put x.2 ∈ e.put.range from ⟨_,rfl⟩)) (q y.1)
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul]
    rw [mul_assoc,← mul_assoc (q y.1),c,mul_assoc,mul_assoc]

lemma twist_index {q : G →* Q} (e : Pin p Q) (hq : Function.Surjective q) :
    (twist q e).ker.index = Nat.card Q := by
  have hs : Function.Surjective (twist q e) := by
    intro y
    obtain ⟨x,h⟩ := hq y
    exact ⟨(x,1),by change q x * e.put 1 = _; rw [h,map_one,mul_one]⟩
  rw [index_eq_card]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hs).toEquiv

abbrev secret (G : Type*) [Group G] (p : ℕ) : Subgroup (G × Key p) :=
  (⊤ : Subgroup G).prod ⊥

lemma secret_index (G : Type*) [Group G] (p : ℕ) : (secret G p).index = p := by
  rw [secret,index_prod,index_top,index_bot,one_mul,card_key]

lemma twist_private {q : G →* Q} (e : Pin p Q) (hq : Function.Surjective q)
    [Fact p.Prime] : ¬ (twist q e).ker ≤ secret G p := by
  haveI : Nontrivial (Key p) := Finite.one_lt_card_iff_nontrivial.mp
    ((card_key p).symm ▸ (Fact.out : Nat.Prime p).one_lt)
  obtain ⟨d,hd⟩ := exists_ne (1 : Key p)
  obtain ⟨x,hx⟩ := hq (e.put d)⁻¹
  have hh : (x,d) ∈ (twist q e).ker := by
    change q x * e.put d = 1
    rw [hx,inv_mul_cancel]
  exact fun h => hd (h hh).2

lemma twist_parent (q : G →* Q) (e : Pin p Q) :
    (twist q e).ker ≤ (e.put.range.comap q).prod ⊤ := by
  intro z hz
  change q z.1 * e.put z.2 = 1 at hz
  exact ⟨⟨z.2⁻¹,by rw [map_inv,eq_inv_of_mul_eq_one_left hz]⟩,mem_top _⟩

lemma pair_qualified (q : G →* Q) (e : Pin p Q) (h : Nontrivial Q) :
    q.ker.prod ⊤ ⊓ (twist q e).ker ≤ secret G p := by
  intro z hz
  have hy : q z.1 = 1 := hz.1.1
  have ha : q z.1 * e.put z.2 = 1 := hz.2
  rw [hy,one_mul] at ha
  exact ⟨mem_top _,e.faithful h (ha.trans (map_one e.put).symm)⟩

end SecretForcing.Group
