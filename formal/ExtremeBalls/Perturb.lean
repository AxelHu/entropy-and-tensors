import ExtremeBalls.Bare

/-! Strict comparisons survive all sufficiently small label perturbations. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [NormedAddCommGroup E] {p q h : W → E} {S T : Finset W}

def Preserves (p q : W → E) := ∀ S T, bare p S < bare p T → bare q S < bare q T

lemma Preserves.trans (hp : Preserves p q) (hq : Preserves q h) : Preserves p h :=
  fun S T hlt => hq S T (hp S T hlt)

variable [Fintype W]

def ties (p : W → E) :=
  univ.filter fun z : Finset W × Finset W => bare p z.1 = bare p z.2

lemma Preserves.ties_subset (hp : Preserves p q) : ties q ⊆ ties p := by
  rintro ⟨S,T⟩ hz
  have e : bare q S = bare q T := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact le_antisymm (le_of_not_gt fun hn => (hp T S hn).ne e.symm)
    (le_of_not_gt fun hn => (hp S T hn).ne e)

variable [ProperSpace E]

lemma bare_mono (p : W → E) (h : S ⊆ T) : bare p S ≤ bare p T := by
  obtain ⟨x,hx⟩ := bare_attains p T
  exact bare_le (bare_nonneg _ _) fun i hi => hx i (h hi)

lemma bare_agree (h : ∀ i ∈ S, p i = q i) : bare p S = bare q S := by
  obtain ⟨x,hx⟩ := bare_attains p S
  obtain ⟨y,hy⟩ := bare_attains q S
  exact le_antisymm (bare_le (x:=y) (bare_nonneg _ _) (by intro i hi; rw [h i hi]; exact hy i hi))
    (bare_le (x:=x) (bare_nonneg _ _) (by intro i hi; rw [← h i hi]; exact hx i hi))

lemma bare_lip {a : ℝ} (ha : 0 ≤ a) (hp : ∀ i, dist (q i) (p i) ≤ a) (S : Finset W) :
    bare q S ≤ bare p S + a := by
  obtain ⟨x,hx⟩ := bare_attains p S
  rw [add_comm]
  exact bare_le (add_nonneg ha (bare_nonneg _ _)) (x:=x) fun i hi =>
    (dist_triangle _ _ _).trans (add_le_add (hp i) (hx i hi))

theorem stable (p : W → E) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : W → E, (∀ i, dist (q i) (p i) < ε) → Preserves p q := by
  let F := univ.filter fun z : Finset W × Finset W => bare p z.1 < bare p z.2
  obtain ⟨ε,hε,he⟩ := ToleranceClocks.Basin.margin F
    (fun z => (bare p z.2 - bare p z.1)/2)
    (fun _ hz => half_pos (sub_pos.mpr (mem_filter.mp hz).2))
  refine ⟨ε,hε,fun q hq S T hlt => ?_⟩
  have hs : ε < (bare p T - bare p S)/2 := he (S,T) (mem_filter.mpr ⟨mem_univ _,hlt⟩)
  linarith [bare_lip hε.le (fun i => (hq i).le) S,
    bare_lip (p:=q) (q:=p) hε.le (fun i => (dist_comm _ _).le.trans (hq i).le) T]

omit [ProperSpace E] in
theorem refined (p : W → E) :
    ∃ q, Preserves p q ∧ ∀ h, Preserves q h → ∀ S T, bare q S = bare q T → bare h S = bare h T := by
  let P (n : ℕ) := ∃ q, Preserves p q ∧ #(ties q) = n
  have e : ∃ n, P n := ⟨_,p,fun _ _ he => he,rfl⟩
  obtain ⟨q,hq,eq⟩ := Nat.find_spec e
  refine ⟨q,hq,fun h hh S T ht => ?_⟩
  have hmin : #(ties q) ≤ #(ties h) := eq.le.trans (Nat.find_min' e ⟨_,hq.trans hh,rfl⟩)
  have he : ties h = ties q := eq_of_subset_of_card_le hh.ties_subset hmin
  have hm : (S,T) ∈ ties h := he.symm ▸ (show (S,T) ∈ ties q from
    mem_filter.mpr ⟨mem_univ _,ht⟩)
  exact (mem_filter.mp hm).2

end ExtremeBalls
