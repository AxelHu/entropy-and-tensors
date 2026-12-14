import CyclicCovers.Action
import Mathlib.Data.Fintype.Pi

/-! The deterministic part of sparsification. An edge in a blow-up
chooses one copy at each incident vertex; values at other vertices do
not matter. Demands may vary from edge to edge and are not bounded. -/
namespace CyclicCovers.Sparse
open Finset
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {H : Finset (Finset V)} {Γ : Finset V → (V → I) → Prop}
  {b : Finset V → ℕ} {a : V → ℕ} {w : V → I → ℕ} {K : ℕ}

def Meets (H : Finset (Finset V)) (b : Finset V → ℕ) (a : V → ℕ) : Prop :=
  ∀ e ∈ H, b e ≤ ∑ v ∈ e, a v

def MeetsLift (H : Finset (Finset V)) (Γ : Finset V → (V → I) → Prop)
    (b : Finset V → ℕ) (w : V → I → ℕ) : Prop :=
  ∀ e ∈ H, ∀ x, Γ e x → b e ≤ ∑ v ∈ e, w v (x v)

def Boxes (H : Finset (Finset V)) (Γ : Finset V → (V → I) → Prop) (K : ℕ) : Prop :=
  ∀ e ∈ H, ∀ S : V → Finset I, (∀ v ∈ e, K ≤ (S v).card) →
    ∃ x, Γ e x ∧ ∀ v ∈ e, x v ∈ S v

def Expands (H : Finset (Finset V)) (Γ : Finset V → (V → I) → Prop) (K A : ℕ) : Prop :=
  ∀ e ∈ H, ∀ v ∈ e, ∀ S : Finset I, 0 < S.card → S.card < K →
    ∀ D : V → Finset I, ∑ u ∈ e.erase v, (D u).card ≤ A * S.card →
      ∃ x, Γ e x ∧ x v ∈ S ∧ ∀ u ∈ e.erase v, x u ∉ D u

def Tight (H : Finset (Finset V)) (b : Finset V → ℕ) (a : V → ℕ) : Prop :=
  ∀ v, 0 < a v → ∃ e ∈ H, v ∈ e ∧ ∑ u ∈ e, a u = b e

omit [DecidableEq I] in
lemma quantile (w : I → ℕ) (hk : 0 < K) (ht : K ≤ Fintype.card I) :
    ∃ q, K ≤ (univ.filter fun i => w i ≤ q).card ∧
      (univ.filter fun i => w i < q).card < K := by
  have h : ∃ q, K ≤ (univ.filter fun i => w i ≤ q).card := by
    refine ⟨∑ i, w i,?_⟩
    have ht' (i : I) : w i ≤ ∑ j, w j := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    simpa [ht'] using ht
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  by_cases e : Nat.find h = 0
  · simpa [e] using hk
  have hp := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
  have eq (j : ℕ) : j < Nat.find h ↔ j ≤ Nat.find h - 1 := by omega
  simp only [eq]
  exact lt_of_not_ge hp

lemma tighten (ha : Meets H b a) :
    ∃ f : V → ℕ, Meets H b f ∧ Tight H b f ∧ ∀ v, f v ≤ a v := by
  classical
  let P := (Fintype.piFinset (fun v => Iic (a v))).filter (Meets H b)
  obtain ⟨f,hf,hm⟩ := exists_min_image P (fun g => ∑ v, g v)
    ⟨a,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ => mem_Iic.mpr le_rfl,ha⟩⟩
  obtain ⟨he,hh⟩ := mem_filter.mp hf
  have hu := fun v => mem_Iic.mp (Fintype.mem_piFinset.mp he v)
  refine ⟨f,hh,?_,hu⟩
  intro v hv
  by_contra! hn
  let g := Function.update f v (f v-1)
  have hg : ∀ s : Finset V, v ∈ s → ∑ u ∈ s, g u + 1 = ∑ u ∈ s, f u := by
    intro s hs
    have h₀ : ∑ u ∈ s.erase v, g u = ∑ u ∈ s.erase v, f u :=
      sum_congr rfl fun _ h => Function.update_of_ne (mem_erase.mp h).1 _ _
    rw [← add_sum_erase _ _ hs,← add_sum_erase _ f hs,h₀]
    simp only [g,Function.update_self]; omega
  have h₁ : g ∈ P := by
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro u
      apply mem_Iic.mpr
      by_cases eu : u = v
      · subst u; exact le_trans (by simp [g]) (hu v)
      rw [show g u = f u from Function.update_of_ne eu _ _]
      exact hu u
    intro s hs
    have h := hh s hs
    by_cases ev : v ∈ s
    · have := hg s ev
      have := hn s hs ev
      omega
    have hg' : ∑ u ∈ s, g u = ∑ u ∈ s, f u :=
      sum_congr rfl fun u h => Function.update_of_ne (show u ≠ v from fun eq => ev (eq ▸ h)) _ _
    rwa [hg']
  have := hm g h₁
  have := hg _ (mem_univ v)
  omega

omit [DecidableEq I] in
theorem truncate (hk : 0 < K) (ht : K ≤ Fintype.card I)
    (hx : Boxes H Γ K) (hw : MeetsLift H Γ b w) :
    ∃ f, Meets H b f ∧ Tight H b f ∧ ∀ v, (univ.filter fun i => w v i < f v).card < K := by
  choose q hq hs using fun v => quantile (w v) hk ht
  have h : Meets H b q := by
    intro e he
    obtain ⟨x,hg,hu⟩ := hx e he (fun v => univ.filter fun i => w v i ≤ q v) (fun v _ => hq v)
    apply le_trans (hw e he _ hg)
    exact sum_le_sum (fun _ hv => (mem_filter.mp (hu _ hv)).2)
  obtain ⟨f,hf,hm,hl⟩ := tighten h
  refine ⟨f,hf,hm,fun v => lt_of_le_of_lt (card_le_card ?_) (hs v)⟩
  exact fun i hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (hl v)⟩

end CyclicCovers.Sparse
