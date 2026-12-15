import ExactTuza.Extensions

/-! All surviving vertices have a polynomial degree lower bound by repeated extension of a face. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

lemma degree (hl : s.Long m) (hr : y ∉ s.rare m) {n : ℕ} (hy : y ∈ T)
    (hT : (s.star T).Nonempty) (hn : #T+n=b) :
    m^n ≤ b^n * #(s.star T) := by
  induction n generalizing T with
  | zero => simpa using card_pos.mpr hT
  | succ n ih =>
    obtain ⟨i,hi⟩ := hT
    obtain ⟨z,hz,hs⟩ := pivot hi (by omega)
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    have hh (x) (hx : x ∈ s.B i \ s.holes i) :
        m^n ≤ b^n * #((s.star T).filter fun j => x ∈ s.Q j) := by
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      obtain ⟨j,hj,hq⟩ := swap_coord hx hx' hz
      have ht : (s.star (insert x T)).Nonempty := ⟨j,mem_filter.mpr
        ⟨hj,by rw [hq]; exact insert_subset_insert _ hs⟩⟩
      have hu : s.star (insert x T) ⊆ (s.star T).filter fun j => x ∈ s.Q j := by
        intro k hk
        obtain ⟨hk,hu⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hk,(subset_insert _ _).trans hu⟩,
          hu (mem_insert_self _ _)⟩
      refine (ih (mem_insert_of_mem hy) ht ?_).trans (Nat.mul_le_mul_left _ (card_le_card hu))
      rw [card_insert_of_notMem (fun e => miss hi hx (he e))]
      omega
    have hu := incidence_mul (b^n) hh (fun j hj => s.width_le j (mem_filter.mp hj).1)
    have hm : m ≤ #(s.B i \ s.holes i) :=
      le_trans (by omega : m ≤ 15*m) (broad hl hi (few_bad hr hi (he hy)))
    rw [pow_succ,pow_succ,mul_comm (m^n)]
    exact ((Nat.mul_le_mul_right _ hm).trans hu).trans_eq (by ring)

lemma rest_size (hb : 0 < b) (hm : 0 < m) (hl : s.Long m) (hh : a+b ≤ L*m) :
    #(s.Y \ s.rare m) ≤ b^b*L^b*m := by
  have hd (y) (hy : y ∈ s.Y \ s.rare m) :
      m^(b-1) ≤ b^(b-1) * #(s.I.filter fun i => y ∈ s.Q i) := by
    obtain ⟨hy,hr⟩ := mem_sdiff.mp hy
    obtain ⟨i,hi,hq⟩ := mem_biUnion.mp hy
    have ht : (s.star {y}).Nonempty := ⟨i,mem_filter.mpr ⟨hi,singleton_subset_iff.mpr hq⟩⟩
    simpa [star] using degree hl hr (n:=b-1) (mem_singleton_self y) ht (by simp; omega)
  have hI : #s.I ≤ (L*m)^b :=
    s.count.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hh _))
  apply le_of_mul_le_mul_right _ (pow_pos hm (b-1))
  refine (incidence_mul (b^(b-1)) hd s.width_le).trans ?_
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right b hI)).trans_eq ?_
  have hb' : b^(b-1)*b=b^b := by rw [← pow_succ,Nat.sub_add_cancel hb]
  have hm' : m^(b-1)*m=m^b := by rw [← pow_succ,Nat.sub_add_cancel hb]
  rw [mul_pow,← hm',← hb']
  ring

end Sys

end ExactTuza
