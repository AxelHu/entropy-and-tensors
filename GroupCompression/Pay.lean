import GroupCompression.Cut

/-! No further factor is lost when eliminating all the active pivots. -/
noncomputable section
namespace GroupCompression
open Subgroup QuotientGroup
open scoped commutatorElement

def avg {A : Type*} [Finite A] (f : A → ℝ) : ℝ :=
  letI := Fintype.ofFinite A
  (∑ a, f a) / Nat.card A

theorem avg_def {A : Type*} [Fintype A] (f : A → ℝ) :
    avg f = (∑ a, f a) / Nat.card A := by
  unfold avg
  rw [Subsingleton.elim (Fintype.ofFinite A) (inferInstance : Fintype A)]

lemma avg_const {A : Type*} [Finite A] [Nonempty A] (k : ℝ) :
    avg (fun _ : A => k) = k := by
  letI := Fintype.ofFinite A
  rw [avg_def,Finset.sum_const,Finset.card_univ,nsmul_eq_mul, Nat.card_eq_fintype_card]
  have h := pos A
  rw [Nat.card_eq_fintype_card] at h
  exact mul_div_cancel_left₀ _ h.ne'

lemma avg_add {A : Type*} [Finite A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by
  letI := Fintype.ofFinite A
  simp only [avg_def,Finset.sum_add_distrib,add_div]

lemma avg_mul {A : Type*} [Finite A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by
  letI := Fintype.ofFinite A
  simp only [avg_def, ← Finset.mul_sum,mul_div_assoc]

lemma avg_le {A : Type*} [Finite A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    avg f ≤ avg g := by
  letI := Fintype.ofFinite A
  rw [avg_def,avg_def]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (Nat.cast_nonneg _)

lemma avg_equiv {A B : Type*} [Finite A] [Finite B] (e : A ≃ B) (f : B → ℝ) :
    avg (fun a => f (e a)) = avg f := by
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite B
  rw [avg_def,avg_def,Nat.card_congr e,Equiv.sum_comp e f]

variable {G : Type*} [Group G] [Finite G]
lemma avg_shift (f : G → ℝ) (x : G) : avg (fun y => f (y*x)) = avg f :=
  avg_equiv (Equiv.mulRight x) f

lemma step_avg {B K : Subgroup G} [B.Normal] [K.Normal] {x : G} (s : shift B K x) :
    len B - len (fix B K x) + 2 * avg (cost (fix B K x) (out s)) ≤ 2 * avg (cost B K) := by
  have h := avg_le (two_ranks s)
  rw [avg_add,avg_const,avg_mul,avg_add,avg_shift,← two_mul] at h
  exact h

theorem compress [Group.IsNilpotent G] (B K : Subgroup G) [hn : B.Normal] [K.Normal] :
    ∃ C D : Subgroup G, C.Normal ∧ D.Normal ∧ C ≤ B ∧ K ≤ D ∧ ⁅(⊤ : Subgroup G),C⁆ ≤ D ∧
      len B - len C = len D - len K ∧ len B - len C ≤ 2 * avg (cost B K) := by
  classical
  revert hn
  induction B using WellFoundedLT.induction generalizing K with
  | ind B ih =>
    intro hn
    letI : B.Normal := hn
    by_cases h : ⁅(⊤ : Subgroup G),B⁆ ≤ K
    · refine ⟨B,K,inferInstance,inferInstance,le_rfl,le_rfl,h,by ring,?_⟩
      have hp := avg_le (cost_nonneg B K)
      rw [avg_const] at hp
      linarith
    obtain ⟨x,s,hx⟩ := pivot B K h
    haveI := cut_normal s
    obtain ⟨C,D,c,d,hc,hd,hcd,e,p⟩ := ih _ hx (out s)
    refine ⟨C,D,c,d,hc.trans hx.le,(out_contains s).trans hd,hcd,?_,?_⟩
    · linarith [cut_price s]
    · linarith [step_avg s]

theorem cheap_derived (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ H : Subgroup G, H.Normal ∧
      len G - len H + len (commutator H) ≤ 4 * avg (cost (⊤ : Subgroup G) ⊥) := by
  obtain ⟨C,D,c,d,hc,hd,hcd,e,p⟩ := compress (⊤ : Subgroup G) ⊥
  refine ⟨C,c,?_⟩
  have h : ⁅C,C⁆ ≤ D := (commutator_mono le_top le_rfl).trans hcd
  rw [← map_subtype_commutator] at h
  have k := len_le h
  rw [len_map _ C.subtype_injective] at k
  rw [len_top,len_bot] at e
  rw [len_top] at p
  linarith
end GroupCompression
