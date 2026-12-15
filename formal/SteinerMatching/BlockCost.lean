import SteinerMatching.Block

/-! Moving the prices dictated by Tutte's obstruction. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {B U : Finset ι} {C : Finset (Finset ι)}
namespace Block
variable (h : Block D p B U C)
include h

lemma mass : (∑ s ∈ C, size s) ≤ size B := by
  have hd : (C : Set (Finset ι)).PairwiseDisjoint id := by
    intro s hs t ht he;exact h.apart s hs t ht he
  have hb : C.biUnion id ⊆ B := by
    intro x hx;obtain ⟨s,hs,hi⟩ := mem_biUnion.mp hx;exact h.sub s hs hi
  have hc := card_le_card hb
  rw [card_biUnion hd] at hc
  unfold size
  exact_mod_cast hc

lemma single (i : ι) :
    (∑ s ∈ C, if i∈s then (1:ℝ) else 0) ≤ (if i∈B then 1 else 0)-(if i∈U then 1 else 0)
      + (if i∈B then 0 else if i∈U then 1 else 0) := by
  by_cases hm : ∃ s ∈ C, i∈s
  · obtain ⟨s,hs,hi⟩ := hm
    have h₁ := h.sub _ hs hi
    have h₂ := disjoint_left.mp (h.avoid _ hs) hi
    rw [sum_eq_single_of_mem s hs]
    · simp [hi,h₁,h₂]
    exact fun t ht hts => if_neg (disjoint_left.mp (h.apart _ hs _ ht (Ne.symm hts)) hi)
  push Not at hm
  rw [sum_eq_zero (fun s hs => if_neg (hm s hs))]
  split_ifs <;> norm_num

lemma inactive (sym : ∀ i j, D i j=D j i) {i j : ι} (hi : i∈B) (hj : j∈B)
    (hi' : i∉U) (hj' : j∉U) (hne : i≠j) (he : D i j=edge i j p) :
    (∑ s ∈ C, sep s i j) = 0 := by
  apply sum_eq_zero
  intro s hs
  have h₁ := fun ha => h.linked _ hs i ha j hj hj' hne he
  have h₂ := fun hb => h.linked _ hs j hb i hi hi' (Ne.symm hne)
    (by rw [sym,edge_comm];exact he)
  by_cases hz : i∈s
  · simp [sep,hz,h₁ hz]
  simp [sep,hz,mt h₂ hz]

def changePrice (U : Finset ι) (C : Finset (Finset ι)) : Point ι :=
  (∑ i ∈ U, vertex i) + ∑ s ∈ C, cut s

lemma legal : Legal p (changePrice U C) :=
  (Legal.sum U vertex (fun i _ => legal_vertex p i)).add
    (Legal.sum C cut (fun _ hs => legal_cut p (h.odd _ hs)))

lemma gain : expense (changePrice U C) ≤ -2 := by
  have he : (U.card:ℝ)+2 ≤ C.card := by exact_mod_cast h.many
  simp only [changePrice,map_add,map_sum,vertex_expense,cut_expense,sum_const,nsmul_eq_mul]
  linarith only [he]

lemma cost : penalty size (changePrice U C) ≤ size B := by
  simpa [changePrice] using h.mass

lemma allows (sym : ∀ i j, D i j=D j i) {i j : ι} (hne : i≠j) (he : D i j=edge i j p) :
    0 ≤ edge i j (changePrice U C) + sep B i j := by
  have hg : edge i j (changePrice U C) =
      (if i∈U then 1 else 0)+(if j∈U then 1 else 0) - ∑ s ∈ C, sep s i j := by
    simp [changePrice,sum_add_distrib,sub_eq_add_neg]
  rw [hg]
  have hb : (∑ s ∈ C, sep s i j) ≤ (∑ s ∈ C, if i∈s then (1:ℝ) else 0)+
      (∑ s ∈ C, if j∈s then (1:ℝ) else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum;intro s _
    unfold sep;split_ifs <;> norm_num
  by_cases hu : i∈B ∧ j∈B ∧ i∉U ∧ j∉U
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := hu
    rw [h.inactive sym h₁ h₂ h₃ h₄ hne he]
    simp [sep,h₁,h₂,h₃,h₄]
  have ha := hb.trans (add_le_add (h.single i) (h.single j))
  have hx : (if i∈U then (1:ℝ) else 0)+(if j∈U then 1 else 0) + sep B i j ≥
      ((if i∈B then 1 else 0)-(if i∈U then 1 else 0)
        + (if i∈B then 0 else if i∈U then 1 else 0))+
      ((if j∈B then 1 else 0)-(if j∈U then 1 else 0)
        + (if j∈B then 0 else if j∈U then 1 else 0)) := by
    unfold sep;split_ifs <;> norm_num;tauto
  linarith only [ha,hx]

end Block
end SteinerMatching.Dual
