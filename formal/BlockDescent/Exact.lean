import BlockDescent.Atomic
import BlockDescent.Joint

/-! Exact rectangular Hall theorem for finite abelian-group pencils. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {H : Type*} [AddCommGroup H] {p q : ℕ}

def Admits {A C : Type*} [AddCommGroup A] [AddCommGroup C] (F : Probe H A C) (p q : ℕ) :=
  Attain (H:=H) (p:=p) (q:=q) (fun _ w => Solves F w)

lemma necessary {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]
    [Finite C] {F : Probe H A C} (a : Admits F p q) : Hall F p q := by
  obtain ⟨b,hb⟩ := a
  let r := b+1
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨w,hw⟩ := hb r (Nat.le_succ _)
  intro S
  let g (x : Fin (p*r) → S) (j : Fin (q*r)) : reach F S :=
    ⟨∑ i, F (w j i) (x i).val,Submodule.sum_mem _ (fun i _ =>
      reach_mem F _ (x i).property)⟩
  have hi : Injective g := by
    intro x y e
    have h : act F w (fun i => (x i).val) = act F w (fun i => (y i).val) :=
      funext fun j => congrArg Subtype.val (congrFun e j)
    exact funext fun i => Subtype.ext (congrFun (hw h) i)
  have h := Nat.card_le_card_of_injective g hi
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin,pow_mul,pow_mul] at h
  exact (Nat.pow_le_pow_iff_left hr.ne').mp h

theorem hall_induction [Finite H] (hp : 0 < p) (hq : 0 < q) (N : ℕ) :
    ∀ {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C] [Finite A] [Finite C]
      (F : Probe H A C), Nat.card A ≤ N → Hall F p q → Admits F p q := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro A C _ _ _ _ F bound h
    by_cases strict : Strict F p q
    · exact indecomposable hp hq h strict
    unfold Strict at strict
    push Not at strict
    obtain ⟨S,nz,nt,e⟩ := strict
    have h₁ := ih _ ((subcard nt).trans_le bound) _ le_rfl (h.inside S)
    haveI := Finite.of_surjective _ S.mkQ_surjective
    haveI := Finite.of_surjective _ (reach F S).mkQ_surjective
    have h₂ := ih _ ((quotcard nz).trans_le bound) _ le_rfl (h.outside (h S |>.antisymm e))
    obtain ⟨b,hb⟩ := combine (uniform_solves p q (inside F S))
      (uniform_solves p q (outside F S)) h₁ h₂
    refine ⟨b,fun r hr => ?_⟩
    obtain ⟨w,hw,hv⟩ := hb r hr
    exact ⟨w,gather hw hv⟩

theorem hall_iff {A : Type u} {C : Type v} [AddCommGroup A] [AddCommGroup C]
    [Finite A] [Finite C] [Finite H] (F : Probe H A C) (hp : 0 < p) (hq : 0 < q) :
    Hall F p q ↔ Admits F p q :=
  ⟨hall_induction hp hq _ F le_rfl, necessary⟩

theorem simultaneous {ι : Type*} [Finite ι]
    {A : ι → Type u} {C : ι → Type v}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Finite (A i)] [∀ i, Finite (C i)] [Finite H]
    (F : ∀ i, Probe H (A i) (C i)) (hp : 0 < p) (hq : 0 < q)
    (expansion : ∀ i, Hall (F i) p q) :
    ∃ b : ℕ, ∀ r ≥ b, ∃ w : Board H p q r, ∀ i, Solves (F i) w :=
  joint (fun i _ w => Solves (F i) w) (fun i => uniform_solves p q (F i))
    (fun i => (hall_iff _ hp hq).mp (expansion i))

end
end BlockDescent
