import BiasSpectrum.FiniteList

/-! The leading coefficient of a surviving model is bounded by the
translation stabilizer of the law in question. This allows arbitrary
lower-weight refinements, not just refinements of the full slot. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

lemma length_mono {m n : ℕ} (h : m ∣ n) (hn : 0 < n) :
    primeLength m ≤ primeLength n := by
  obtain ⟨k,rfl⟩ := h
  rw [length_mul (Nat.pos_of_mul_pos_right hn) (Nat.pos_of_mul_pos_left hn)]
  omega

lemma length_strict {m n : ℕ} (h : m ∣ n) (h' : m < n) :
    primeLength m < primeLength n := by
  obtain ⟨k,rfl⟩ := h
  have hk : 1 < k := by
    by_contra! hk
    exact h'.not_ge ((Nat.mul_le_mul_left m hk).trans (by simp))
  have hn := (Nat.zero_le m).trans_lt h'
  rw [length_mul (Nat.pos_of_mul_pos_right hn) (Nat.pos_of_mul_pos_left hn)]
  exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr hk))

def stabilizer (μ : Law A) : AddSubgroup A where
  carrier := {z | ∀ χ, μ χ ≠ 0 → χ z = 1}
  zero_mem' := fun χ _ => χ.map_zero_eq_one
  add_mem' := by
    intro a b ha hb χ hc
    rw [χ.map_add_eq_mul,ha χ hc,hb χ hc,one_mul]
  neg_mem' := by
    intro a ha χ hc
    rw [χ.map_neg_eq_inv,ha χ hc,inv_one]

namespace Model
variable (M : Model κ A N)

lemma stage_represent (h : ∀ L : Model κ A N, L.Step)
    (hf : M.Faithful) {ν : Law A} {a : Rank} (hν : ν ∈ stage (closure M.actual) a) :
    ∃ L : Model κ A N, L.Faithful ∧ ν = L.center ∧ a ≤ L.weight := by
  induction M using WellFounded.induction (InvImage.wf (fun L : Model κ A N => L.weight) Ordinal.lt_wf) with
  | h M ih =>
    by_cases e : ν = M.center
    · refine ⟨M,hf,e,?_⟩
      by_contra! hw
      rw [stage_stop (M.limit_laws h).2 hw] at hν
      exact hν
    obtain ⟨S,O,ho,hx,hc,hs⟩ := M.refinement (h M) ν e
    have hc' := local_close ho (isClosed_biUnion_finset fun _ _ => isClosed_closure) hc
    have he := stage_neighborhood ho hc' a ⟨hx,hν⟩
    rw [stage_biUnion (fun m => closure (actual m)) S (fun _ _ => isClosed_closure)] at he
    obtain ⟨L,hL,hν⟩ := mem_iUnion₂.mp he
    exact ih L (hs L hL).1 ((hs L hL).2 hf) hν

omit [NeZero N] in
lemma top_stabilizes [Fintype A] (hf : M.Faithful) (s : Slot κ) (hs : s.val = Finset.univ) :
    M.cost s ≤ primeLength (Fintype.card (stabilizer M.center)) := by
  obtain ⟨g,hi,he⟩ := hf s hs
  have hg : g.range ≤ stabilizer M.center := by
    rintro _ ⟨z,rfl⟩ χ hc
    apply (mul_eq_left₀ hc).mp
    unfold center law mean
    rw [Finset.expect_mul]
    exact Fintype.expect_equiv (Equiv.addRight (Pi.single s z)) _ _
      (fun x => by simp only [Equiv.coe_addRight,he,AddChar.map_add_eq_mul])
  have hd := AddSubgroup.card_dvd_of_le hg
  let e := Equiv.ofBijective g.rangeRestrict
    ⟨fun _ _ he => hi (congrArg Subtype.val he),g.rangeRestrict_surjective⟩
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hd
  exact length_mono hd Fintype.card_pos

omit [NeZero N] in
lemma top_weight [Fintype A] (hf : M.Faithful) {d : ℕ}
    (hk : Fintype.card κ = d+2) :
    M.weight < ω^(d:Rank) * ((primeLength (Fintype.card (stabilizer M.center))+1 : ℕ) : Rank) := by
  let t : Slot κ := ⟨Finset.univ,Finset.card_pos.mp (by rw [Finset.card_univ,hk];omega)⟩
  unfold weight
  rw [hk,show d+2-1=d+1 by omega]
  apply tally_head
  unfold counts
  rw [Finset.sum_eq_single t]
  · rw [if_pos (show t.val.card = d+2 by rw [←hk];exact Finset.card_univ)]
    exact Nat.lt_succ_of_le (M.top_stabilizes hf _ rfl)
  · intro s _ hs
    exact if_neg (fun h => hs (Subtype.ext (Finset.eq_univ_of_card _ (h.trans hk.symm))))
  simp

theorem stage_stabilizer [Fintype A] (h : ∀ L : Model κ A N, L.Step)
    (hf : M.Faithful) {ν : Law A} {d j : ℕ} (hk : Fintype.card κ = d+2)
    (hν : ν ∈ stage (closure M.actual) (ω^(d:Rank)*j)) :
    j ≤ primeLength (Fintype.card (stabilizer ν)) := by
  obtain ⟨L,hl,rfl,hw⟩ := M.stage_represent h hf hν
  have le := hw.trans_lt (L.top_weight hl hk)
  by_contra! hj
  exact le.not_ge (mul_le_mul_right (by exact_mod_cast hj) _)

#print axioms stage_stabilizer
end Model


end
end BiasSpectrum
