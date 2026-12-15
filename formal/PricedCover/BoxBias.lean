import PricedCover.Volume

/-! Enlarging zero boxes: unnormalized character sums are monotone
as long as one unchanged slot is available for contraction. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}


open scoped Classical
variable [NeZero p] [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (T : Data p m I V → Cyc p m)

def hush (i : I) (K : I → Obs p m V) := (block K).filter fun x =>
  ∀ v ∈ K i, T (update x i v) = 0

lemma block_sum (h : DataMulti T) (i : I) (K : I → Obs p m V) :
    ∑ x ∈ block K, ZMod.stdAddChar (T x) = ((hush T i K).card : ℂ) := by
  classical
  let Ψ := ZMod.stdAddChar (N:=p^m)
  have shift (v : K i) :
      (∑ x ∈ block K, Ψ (T (update x i (x i + v.val)))) = ∑ x ∈ block K, Ψ (T x) := by
    let u : Data p m I V := update 0 i v.val
    have mu (j) : u j ∈ K j := by
      by_cases e : j = i
      · subst j;simp [u]
      simp [u,e,update_of_ne]
    apply Finset.sum_equiv (Equiv.addRight u)
    · intro x
      change x ∈ block K ↔ x+u ∈ block K
      simp only [block,mem_filter,mem_univ,true_and,Pi.add_apply]
      exact forall_congr' fun j => ((K j).add_mem_iff_left (mu j)).symm
    intro x _
    have e : update x i (x i + v.val) = x + u := by
      funext j
      by_cases a : j = i
      · subst j; simp [u]
      simp [u,a,update_of_ne]
    exact congrArg (fun y => Ψ (T y)) e
  have inner (x : Data p m I V) (hx : x ∈ block K) :
      (∑ v : K i, Ψ (T (update x i (x i + v.val)))) =
      if ∀ v ∈ K i, T (update x i v) = 0 then (Fintype.card (K i) : ℂ) else 0 := by
    let z : K i := ⟨x i,(mem_filter.mp hx).2 i⟩
    let f : K i → Cyc p m := fun v => T (update x i v.val)
    have e := character_sum f (fun a b => h x i a.val b.val)
    have q : (∀ v, f v = 0) ↔ ∀ v ∈ K i, T (update x i v) = 0 :=
      ⟨fun r v hv => r ⟨v,hv⟩,fun r v => r v.val v.property⟩
    simp only [q] at e
    exact (Fintype.sum_equiv (Equiv.addLeft z) _ _ (fun _ => rfl)).trans e
  have e : ∑ v : K i, ∑ x ∈ block K, Ψ (T (update x i (x i + v.val))) =
      (Fintype.card (K i) : ℂ) * ∑ x ∈ block K, Ψ (T x) := by
    simp_rw [shift];rw [sum_const,card_univ,nsmul_eq_mul]
  rw [sum_comm,sum_congr rfl inner,←sum_filter,sum_const,nsmul_eq_mul,mul_comm] at e
  have z : (Fintype.card (K i) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α:=K i)).ne'
  exact (mul_left_cancel₀ z e).symm

lemma hush_mono (i : I) (K L : I → Obs p m V) (h : ∀ j, K j ≤ L j)
    (he : K i = L i) : (hush T i K).card ≤ (hush T i L).card := by
  apply card_le_card
  intro x hx
  obtain ⟨hm,q⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun j =>
    h j ((mem_filter.mp hm).2 j)⟩,by rw [←he];exact q⟩

theorem quiet_box (h : DataMulti T) (i j : I) (hne : i ≠ j) (K : I → Obs p m V)
    (z : ∀ x ∈ block K, T x = 0) :
    (block K).card ≤ (quiet i T).card := by
  let L : I → Obs p m V := update K i ⊤
  have lk (r : I) : K r ≤ L r := by
    by_cases e : r = i
    · subst r;simp [L]
    simp [L,update_of_ne,e]
  have e₁ : (block K).card = (hush T j K).card := by
    have e := block_sum T h j K
    rw [sum_congr rfl (fun x hx => by rw [z x hx,AddChar.map_zero_eq_one] :
       ∀ x ∈ block K, ZMod.stdAddChar (T x) = (1:ℂ)),sum_const,nsmul_eq_mul,mul_one] at e
    exact_mod_cast e
  have e₂ : (hush T j L).card = (hush T i L).card := by
    exact_mod_cast (block_sum T h j L).symm.trans (block_sum T h i L)
  have q : (hush T i L).card ≤ (quiet i T).card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun v => (mem_filter.mp hx).2 v (by simp [L])⟩
  rw [e₁]
  exact (hush_mono T j K L lk (by simp [L,update_of_ne,hne.symm])).trans (e₂.le.trans q)

end
end PricedCover
