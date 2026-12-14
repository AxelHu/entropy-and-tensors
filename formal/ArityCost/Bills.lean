import ArityCost.Reserve

/-! The product budget controls two different bills: failed pivots
on a single spare color, and the total observed charges over all colors. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

abbrev labels (p : ℕ) := Slots m → h.label p

def cheap (K : h.labels p) : Prop :=
  ∏ s, Nat.card (h.space p ⧸ K s) < p^(m*b*(m*n))

variable {h} {K : h.labels p}

omit [NeZero p] in
lemma small_total (hp : p.Prime) (e : h.cheap K)
    (c : Slots m → ℕ) (w : ∀ s, p^(m*b*c s) ≤ Nat.card (h.space p ⧸ K s)) :
    ∑ s, c s < m*n := by
  have l := lt_of_le_of_lt (prod_le_prod' (fun s (_ : s ∈ (univ : Finset (Slots m))) => w s)) e
  rw [Finset.prod_pow_eq_pow_sum,←Finset.mul_sum] at l
  exact (not_le.mp fun g => l.not_ge (Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ g)))

lemma common (hp : p.Prime) (e : h.cheap K) (i : Fin n) (f : Slots m → Bool) :
    ∃ r, ∀ s, h.pivot (K s) i (f s) r := by
  classical
  let D := fun s => h.blocked (K s) i (f s)
  have a : (univ.biUnion D).card < (univ : Finset (Rows m n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact card_biUnion_le.trans_lt (small_total hp e (fun s => (D s).card)
      (fun s => h.reserve i (K s) (f s)))
  obtain ⟨r,_,q⟩ := exists_mem_notMem_of_card_lt_card a
  refine ⟨r,fun s => ?_⟩
  by_contra z
  exact q (mem_biUnion.mpr ⟨s,mem_univ _,mem_filter.mpr ⟨mem_univ _,z⟩⟩)

lemma free_set (hp : p.Prime) (e : h.cheap K) :
    ∃ i : Fin n, ∃ S : Finset (Slots m), S.card = m ∧
    ∀ s ∈ S, i ∉ h.stair.bill p (h.reads (K s)) := by
  let D := fun s => h.stair.bill p (h.reads (K s))
  have a := small_total hp e (fun s => (D s).card)
    (fun s => (h.stair.bill_cost hp (h.reads (K s))).trans (h.size_le (K s)))
  let V := fun i => univ.filter (fun s => i ∈ D s)
  have eq : ∑ i : Fin n, (V i).card = ∑ s, (D s).card := by
    simp only [V,card_filter]
    rw [sum_comm]
    simp
  have g : ∃ i : Fin n, (V i).card < m := by
    by_contra! z
    have w := sum_le_sum (s:=univ) (fun j _ => z j)
    rw [eq,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm n] at w
    exact a.not_ge w
  obtain ⟨i,u⟩ := g
  have enough : m ≤ (V i)ᶜ.card := by
    rw [card_compl,Fintype.card_fin];omega
  obtain ⟨S,d,sz⟩ := exists_subset_card_eq enough
  exact ⟨i,S,sz,fun s hs y => mem_compl.mp (d hs) (mem_filter.mpr ⟨mem_univ _,y⟩)⟩

end Scale

end
end ArityCost
