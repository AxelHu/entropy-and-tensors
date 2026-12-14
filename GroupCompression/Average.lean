import GroupCompression.Pay

/-! Two uniform coordinates conditioned on commuting. -/
noncomputable section
namespace GroupCompression
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

def clan (x : G) := fix (⊤ : Subgroup G) ⊥ x
def breadth (x : G) := len G - len (clan x)

omit [Finite G] in
lemma clan_iff {x y : G} : y ∈ clan x ↔ Commute x y := by
  rw [clan,mem_fix,mem_bot,commutatorElement_eq_one_iff_commute,and_iff_right (mem_top _)]

lemma restrict_breadth (B : Subgroup G) (u : B) :
    cost (⊤ : Subgroup B) ⊥ u ≤ breadth u.val := by
  have e : clan u = (clan u.val).subgroupOf B := by
    ext y
    rw [clan_iff, mem_subgroupOf,clan_iff]
    exact ⟨fun h => congrArg Subtype.val h.eq, fun h => Subtype.ext h.eq⟩
  have h := join_bound (le_top : clan u.val ≤ ⊤) (le_top : B ≤ ⊤)
  rw [len_top] at h
  rw [cost,len_top,← clan,e,len_within,breadth]
  linarith

abbrev Pairs (G : Type*) [Group G] := {p : G × G // Commute p.1 p.2}

instance : Nonempty (Pairs G) := ⟨⟨(1,1),Commute.refl _⟩⟩

def splitPairs (G : Type*) [Group G] : Pairs G ≃ Σ x : G, clan x where
  toFun p := ⟨p.1.1,p.1.2,clan_iff.mpr p.property⟩
  invFun p := ⟨(p.1,p.2.val),clan_iff.mp p.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def swapPairs (G : Type*) [Group G] : Pairs G ≃ Pairs G where
  toFun p := ⟨(p.1.2,p.1.1),p.property.symm⟩
  invFun p := ⟨(p.1.2,p.1.1),p.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma cpReal (G : Type*) [Group G] :
    (commProb G : ℝ) = (Nat.card (Pairs G) : ℝ) / (Nat.card G : ℝ)^2 := by
  rw [commProb_def]; push_cast; rfl

def weight (p : Pairs G) : ℝ := (Nat.card G : ℝ) / (Nat.card (clan p.val.1) : ℝ)

lemma count_weight (G : Type*) [Group G] [Finite G] :
    avg (weight (G := G)) = (commProb G : ℝ)⁻¹ := by
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (Pairs G)
  letI (x : G) := Fintype.ofFinite (clan x)
  have h : ∑ p : Pairs G, weight p =
      ∑ q : Σ x : G, clan x, (Nat.card G : ℝ) / (Nat.card (clan q.1) : ℝ) :=
    Fintype.sum_equiv (splitPairs G) _ _ (fun _ => rfl)
  rw [avg_def,h,Fintype.sum_sigma, cpReal, inv_div]
  have h1 : ∀ x : G, (∑ _ : clan x, (Nat.card G : ℝ) / (Nat.card (clan x) : ℝ)) =
      (Nat.card G : ℝ) := by
    intro x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    field_simp [pos (clan x)]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,sq]

lemma log_cp (G : Type*) [Group G] [Finite G] :
    avg (fun p : Pairs G => breadth p.val.1) ≤ - Real.log (commProb G : ℝ) := by
  have hc : 0 < (commProb G : ℝ) := by rw [cpReal]; exact div_pos (pos _) (pow_pos (pos _) _)
  have h : ∀ p : Pairs G, breadth p.val.1 + Real.log (commProb G : ℝ) ≤
      (commProb G : ℝ) * weight p + (-1) := by
    intro p
    have hp : 0 < weight p := div_pos (pos _) (pos _)
    have d := Real.log_le_sub_one_of_pos (mul_pos hc hp)
    rw [Real.log_mul hc.ne' hp.ne', weight, Real.log_div (pos _).ne' (pos _).ne'] at d
    rw [add_comm,breadth,len,len,weight,← sub_eq_add_neg]
    exact d
  have u := avg_le h
  rw [avg_add,avg_const,avg_add,avg_mul,avg_const,count_weight,mul_inv_cancel₀ hc.ne'] at u
  linarith

end GroupCompression
