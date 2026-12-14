import CommutingGraph.Density

/-! A vertex outside the retained subgroup costs at most its ambient centralizer density. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable {E : Finset (V × V)} {J : Subgroup H} {δ : ℝ}

def thin (J : Subgroup H) (δ : ℝ) :=
  ∀ x ∉ J, ((fixedRow ⊤ x).card : ℝ) ≤ δ * size (⊤ : Subgroup H)

def escapes (J : Subgroup H) (x y : H) : ℝ := if x ∉ J ∧ ⁅x,y⁆ = 1 then 1 else 0

lemma escape_bound (ht : thin J δ) (hd : 0 ≤ δ) (x : H) : (𝔼 y, escapes J x y) ≤ δ := by
  by_cases hx : x ∈ J
  · simpa [escapes,hx] using hd
  have he := ht x hx
  rw [Fintype.expect_eq_sum_div_card,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  simp only [escapes,hx,not_false_eq_true,true_and,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one]
  simpa only [fixedRow,size,cells_top,Finset.card_univ] using he

variable [Fintype V]

lemma edge_mean {i j : V} (hij : i ≠ j) (g : H → H → ℝ) :
    (𝔼 f : V → H, g (f i) (f j)) = 𝔼 x, 𝔼 y, g x y := by
  rw [←sweep_mean (fun f : V → H => g (f i) (f j)) i j]
  simp only [sweep_left hij,sweep_right,Finset.expect_const Finset.univ_nonempty]

lemma leak (N : Subgroup H) (hc : Covered E) (ht : thin J δ) (hd : 0 ≤ δ) :
    density H E - mass J N E ∅ ≤ Fintype.card V * δ := by
  choose n hn ha using hc
  rw [density_decomp]
  have h₁ (f : V → H) :
      (if holds ⊥ E f ∧ ¬inside J f then (1:ℝ) else 0) ≤ ∑ i, escapes J (f i) (f (n i)) := by
    have hz (i : V) (_ : i ∈ Finset.univ) : 0 ≤ escapes J (f i) (f (n i)) := by
      unfold escapes;split <;> simp
    split
    · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h.2
      have hr := Subgroup.mem_bot.mp (holds_adj h.1 (ha i))
      simpa only [escapes,if_pos (And.intro hi hr)] using
        (Finset.single_le_sum hz (Finset.mem_univ i))
    exact Finset.sum_nonneg hz
  refine (Finset.expect_le_expect (fun f _ => h₁ f)).trans ?_
  rw [Finset.expect_sum_comm]
  have h₂ (i : V) : (𝔼 f : V → H, escapes J (f i) (f (n i))) ≤ δ := by
    rw [edge_mean (hn i)]
    exact Finset.expect_le Finset.univ_nonempty fun x _ => escape_bound ht hd x
  simpa only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h₂ i)

theorem approximation (h : stable J N) (hs : Simple E) (hc : Covered E)
    (ht : thin J δ) (hd : 0 ≤ δ) :
    mass J N ∅ E ≤ density H E ∧
    density H E - mass J N ∅ E ≤ Fintype.card V * δ + E.card * normed N J J ∧
    (E.Nonempty → mass J N ∅ E = density H E → J = ⊤ ∧ N = ⊥) := by
  obtain ⟨a,b,c⟩ := relax h hs
  have u := mass_le_density J N E
  refine ⟨a.trans u,by linarith [leak N hc ht hd],?_⟩
  intro he heq
  exact ⟨by_contra fun hj => (a.trans_lt (mass_lt_density N hj he)).ne heq,
    by_contra fun hn => ((c he hn).trans_le u).ne heq⟩

end CommutingGraph
