import ExtremeBalls.Prize

/-! Counting pairs and the spare positions on the large side, after restricting to the union of the small sides. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

lemma mass_charge {s b t C : ℕ} (h : t*(s+b).choose b ≤ C) :
    (t:ℝ) ≤ C * mass s b := by
  have hp : (0:ℝ) < (s+b).choose b := by exact_mod_cast Nat.choose_pos (by omega)
  rw [mass,← mul_div_assoc,mul_one,le_div_iff₀ hp]
  exact_mod_cast h

lemma mass_cost {s t r b k : ℕ} (hs : s ≤ r) (hb : b ≤ k) :
    t*(r+k).choose k ≥ t*(s+b).choose b := by
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.choose_le_choose k (Nat.add_le_add_right hs k))
  rw [add_comm s b,add_comm s k,Nat.choose_symm_add,Nat.choose_symm_add (a:=k)]
  exact Nat.choose_le_choose s (Nat.add_le_add_right hb s)

variable {V α : Type} [DecidableEq V]
  {P Q : α → Finset V} {I : Finset α} {r k : ℕ}

lemma Crossed.restrict (h : Crossed I P Q) :
    Crossed I (fun i => P i ∩ I.biUnion Q) Q := by
  refine ⟨fun i hi => (h.1 _ hi).mono_left inter_subset_left,?_⟩
  intro i hi j hj e
  obtain ⟨x,hx,hy⟩ := h.2 i hi j hj e
  exact ⟨x,mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨j,hj,hy⟩⟩,hy⟩

lemma Crossed.charge (h : Crossed I P Q) {C : ℕ} {f : α → ℕ}
    (hf : ∀ i ∈ I, f i * (#(P i)+ #(Q i)).choose #(Q i) ≤ C) :
    ∑ i ∈ I, f i ≤ C := by
  have ht := bollobas (X:=I.biUnion P ∪ I.biUnion Q) h
    (fun i hi => (subset_biUnion_of_mem P hi).trans subset_union_left)
    (fun i hi => (subset_biUnion_of_mem Q hi).trans subset_union_right)
  have hs := sum_le_sum fun i hi => mass_charge (hf i hi)
  rw [← mul_sum] at hs
  have hu := hs.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg C))
  rw [mul_one] at hu
  exact_mod_cast hu

lemma Crossed.count (h : Crossed I P Q) (hp : ∀ i ∈ I, #(P i) ≤ r)
    (hq : ∀ i ∈ I, #(Q i) ≤ k) : #I ≤ (r+k).choose k := by
  have hc := h.charge (f:=fun _ => 1) (C:=(r+k).choose k) (by
    intro i hi
    simpa using mass_cost (t:=1) (hp i hi) (hq i hi))
  simpa using hc

lemma Crossed.spare (h : Crossed I P Q) (hp : ∀ i ∈ I, #(P i) ≤ r)
    (hq : ∀ i ∈ I, #(Q i) ≤ k) :
    ∑ i ∈ I, (r- #(P i)) ≤ crown r k := by
  apply h.charge
  intro i hi
  exact le_trans (mass_cost (r:=#(P i)) le_rfl (hq i hi)) (prize_le (hp i hi))

end ExtremeBalls
