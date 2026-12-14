import BlockDescent.Reach

/-! Cutting off a tight subgroup preserves the Hall inequalities on both factors. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {p q n k : ℕ} {F : Probe H A C} {S T : Submodule ℤ A}

def inside (F : Probe H A C) (S : Submodule ℤ A) : Probe H S C where
  toFun h := (F h).domRestrict S
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def outside (F : Probe H A C) (S : Submodule ℤ A) : Probe H (A ⧸ S) (C ⧸ reach F S) where
  toFun h := S.liftQ ((reach F S).mkQ.comp (F h))
    (fun _ hx => (Submodule.Quotient.mk_eq_zero _).mpr (reach_mem F h hx))
  map_add' := by
    intro x y
    ext z
    change (reach F S).mkQ (F (x+y) z) = (reach F S).mkQ (F x z) + (reach F S).mkQ (F y z)
    simp
  map_smul' := by
    intro a x
    ext z
    change (reach F S).mkQ (F (a • x) z) = a • (reach F S).mkQ (F x z)
    simp

lemma out_mk (h : H) (x : A) :
    outside F S h (S.mkQ x) = (reach F S).mkQ (F h x) := rfl

lemma Hall.inside (h : Hall F p q) (S : Submodule ℤ A) :
    Hall (BlockDescent.inside F S) p q := by
  intro L
  have e : reach (BlockDescent.inside F S) L = reach F (L.map S.subtype) := by
    unfold reach
    simp only [←Submodule.map_comp]
    rfl
  rw [e,←card_emb S L]
  exact h _

lemma reach_outside (F : Probe H A C) (S T : Submodule ℤ A) :
    reach (outside F S) (T.map S.mkQ) = (reach F T).map (reach F S).mkQ := by
  unfold reach outside
  rw [Submodule.map_iSup]
  simp only [←Submodule.map_comp]
  rfl

lemma Hall.outside [Finite A] [Finite C] (h : Hall F p q) (eq : Nat.card S ^ p =
    Nat.card (reach F S) ^ q) : Hall (BlockDescent.outside F S) p q := by
  intro L
  let T := L.comap S.mkQ
  have st : S ≤ T := by
    intro x hx
    change S.mkQ x ∈ L
    rw [show S.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact L.zero_mem
  have e : T.map S.mkQ = L := Submodule.map_comap_eq_of_surjective S.mkQ_surjective L
  have h' := h T
  rw [card_cut st,card_cut (reach_mono F st),mul_pow,mul_pow,←eq,←reach_outside,e] at h'
  erw [e] at h'
  exact Nat.le_of_mul_le_mul_left h' (pow_pos (Nat.card_pos (α:=S)) p)

lemma subcard [Finite A] (h : S ≠ ⊤) : Nat.card S < Nat.card A := by
  haveI : Nontrivial (A ⧸ S) := Submodule.Quotient.nontrivial_iff.mpr h
  haveI : Finite (A ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  rw [S.card_eq_card_quotient_mul_card]
  exact lt_mul_of_one_lt_right Nat.card_pos (Finite.one_lt_card)

lemma quotcard [Finite A] (h : S ≠ ⊥) : Nat.card (A ⧸ S) < Nat.card A := by
  haveI : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr h
  haveI : Finite (A ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  rw [S.card_eq_card_quotient_mul_card]
  exact lt_mul_of_one_lt_left Nat.card_pos Finite.one_lt_card

end
end BlockDescent
