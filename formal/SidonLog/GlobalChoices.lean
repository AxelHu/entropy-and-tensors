import SidonLog.Selection
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Positivity

/-! The infinite deterministic selection in Section 5 of paper #128.
At each stage compactness of the finite choice set turns arbitrarily
many incident constraints into a single finite obstruction. No
independence between these tests is required. -/

noncomputable section

namespace SidonLog.Global
open Finset

theorem select_all {α ι : Type*} (S : Finset α) (I : Set ι)
    (v : ι → α → ℝ) (b T : ι → ℝ) (hne : S.Nonempty)
    (hb : ∀ i ∈ I, 0≤b i)
    (budget : ∀ J : Finset ι, (∀ i ∈ J, i∈I) → ∑ i ∈ J,b i<1)
    (ht : ∀ i ∈ I, 0≤T i) (hv : ∀ i ∈ I, ∀ s ∈ S, 0≤v i s)
    (avg : ∀ i ∈ I, ∑ s ∈ S,v i s ≤ b i*S.card*T i) :
    ∃ s ∈ S, ∀ i ∈ I, v i s≤T i := by
  classical
  by_contra! h
  let bad (s : S) : ι := (h s.1 s.2).choose
  have bad_in (s : S) : bad s ∈ I := (h s.1 s.2).choose_spec.1
  have bad_gt (s : S) : T (bad s)<v (bad s) s.1 := (h s.1 s.2).choose_spec.2
  let J := S.attach.image bad
  have subJ : ∀ i ∈ J, i∈I := by
    intro i hi
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    exact bad_in s
  obtain ⟨s,hs,all⟩ := select_shift S J v b T hne
    (fun i hi => hb i (subJ i hi)) (budget J subJ)
    (fun i hi => ht i (subJ i hi)) (fun i hi => hv i (subJ i hi))
    (fun i hi => avg i (subJ i hi))
  exact (bad_gt ⟨s,hs⟩).not_ge (all _ (mem_image.mpr ⟨⟨s,hs⟩,mem_attach _ _,rfl⟩))

/-- Good finite choices at each scale, with a potentially infinite family
of two-stage risks. Only the explicit row averages and incident budgets
are assumed; no random choices are made in the theorem. -/
structure Data (X : ℕ → Type*) (I : Type*) where
  choices : ∀ n, Finset (X n)
  nonempty : ∀ n, (choices n).Nonempty
  lo : I → ℕ
  hi : I → ℕ
  order : ∀ i, lo i<hi i
  cost : ∀ i, X (lo i) → X (hi i) → ℝ
  risk : I → ℝ
  risk₀ : ∀ i, 0≤risk i
  nonneg : ∀ i x y, x∈choices (lo i) → y∈choices (hi i) → 0≤cost i x y
  expectation : ∀ i,
    ∑ x ∈ choices (lo i), ∑ y ∈ choices (hi i), cost i x y ≤
      risk i^3*(choices (lo i)).card*(choices (hi i)).card
  incident : ∀ n (J : Finset I), (∀ i∈J, lo i=n ∨ hi i=n) →
    ∑ i∈J,risk i<1

namespace Data

variable {X : ℕ → Type*} {I : Type*} (d : Data X I)

def row (i : I) (x : X (d.lo i)) : ℝ :=
  (∑ y ∈ d.choices (d.hi i), d.cost i x y) / (d.choices (d.hi i)).card

private lemma card_pos (n : ℕ) : 0 < ((d.choices n).card:ℝ) :=
  by exact_mod_cast Finset.card_pos.mpr (d.nonempty n)

private lemma row_nonneg (i : I) {x : X (d.lo i)} (hx : x∈d.choices (d.lo i)) :
    0≤d.row i x :=
  div_nonneg (sum_nonneg (fun y hy => d.nonneg i x y hx hy)) (d.card_pos _).le

private lemma row_avg (i : I) :
    ∑ x ∈ d.choices (d.lo i), d.row i x ≤ d.risk i*(d.choices (d.lo i)).card*(d.risk i^2) := by
  simp only [row,div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv]
  apply (div_le_iff₀ (d.card_pos _)).mpr
  convert d.expectation i using 1
  ring

private lemma second_avg (i : I) (x : X (d.lo i)) (h : d.row i x ≤ d.risk i^2) :
    ∑ y ∈ d.choices (d.hi i), d.cost i x y ≤ d.risk i*(d.choices (d.hi i)).card*d.risk i := by
  have e := (div_le_iff₀ (d.card_pos _)).mp h
  convert e using 1
  ring

structure Prefix (n : ℕ) where
  value : ∀ j, X j
  valid : ∀ j<n, value j ∈ d.choices j
  first : ∀ i, d.lo i<n → d.row i (value (d.lo i)) ≤ d.risk i^2
  second : ∀ i, d.hi i<n → d.cost i (value (d.lo i)) (value (d.hi i)) ≤ d.risk i

private def blank : Prefix d 0 where
  value := fun j => (d.nonempty j).choose
  valid := fun _ h => (Nat.not_lt_zero _ h).elim
  first := fun _ h => (Nat.not_lt_zero _ h).elim
  second := fun _ h => (Nat.not_lt_zero _ h).elim

private theorem extend (n : ℕ) (q : Prefix d n) :
    ∃ q' : Prefix d (n+1), ∀ j<n, q'.value j = q.value j := by
  classical
  let J := {i | d.lo i=n ∨ d.hi i=n}
  let test (i : I) (v : X n) : ℝ :=
    if h : d.lo i=n then d.row i (cast (congrArg X h.symm) v)
    else if h' : d.hi i=n then d.cost i (q.value (d.lo i)) (cast (congrArg X h'.symm) v)
    else 0
  let T (i : I) := if d.lo i=n then d.risk i^2 else d.risk i
  have htest₀ : ∀ i∈J, ∀ v∈d.choices n, 0≤test i v := by
    intro i hi v hv
    unfold test
    split
    · rename_i e
      apply d.row_nonneg
      subst n
      exact hv
    · rename_i ne
      have e := hi.resolve_left ne
      rw [dif_pos e]
      apply d.nonneg
      · exact q.valid _ (e ▸ d.order i)
      · subst n
        exact hv
  have havg : ∀ i∈J, ∑ v ∈ d.choices n, test i v ≤ d.risk i*(d.choices n).card*T i := by
    intro i hi
    rcases hi with e|e
    · subst n
      simpa only [test,T,dif_pos,if_pos,cast_eq] using d.row_avg i
    · have ne : d.lo i≠n := (e ▸ d.order i).ne
      subst n
      simpa only [test,T,dif_neg ne,if_neg ne,dif_pos,cast_eq] using
        d.second_avg i (q.value (d.lo i)) (q.first i (d.order i))
  obtain ⟨v,hv,hv'⟩ := select_all (d.choices n) J test d.risk T (d.nonempty n)
    (fun i _ => d.risk₀ i) (d.incident n)
    (fun i _ => by unfold T; split <;> positivity [d.risk₀ i]) htest₀ havg
  let value := Function.update q.value n v
  have here : value n = v := Function.update_self n v q.value
  have prev : ∀ j<n, value j = q.value j :=
    fun j hj => Function.update_of_ne hj.ne v q.value
  refine ⟨⟨value,?_,?_,?_⟩,prev⟩
  · intro j hj
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|h
    · rw [prev j h]; exact q.valid j h
    · subst j; rwa [here]
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
    · rw [prev _ h]; exact q.first i h
    · have hh := hv' i (Or.inl h)
      subst n
      simpa only [test,T,dif_pos,if_pos,cast_eq,here] using hh
  · intro i hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h|h
    · rw [prev _ h,prev _ ((d.order i).trans h)]
      exact q.second i h
    · have h' : d.lo i<n := h ▸ d.order i
      have hh := hv' i (Or.inr h)
      have ne := h'.ne
      rw [prev _ h']
      subst n
      simpa only [test,T,dif_neg ne,if_neg ne,dif_pos,cast_eq,here] using hh

private def prefixes : (n : ℕ) → Prefix d n
  | 0 => d.blank
  | n+1 => (d.extend n (prefixes n)).choose

private theorem prefix_persists (n j : ℕ) (hj : j<n) :
    (d.prefixes n).value j = (d.prefixes (j+1)).value j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h|h
    · exact ((d.extend n (d.prefixes n)).choose_spec j h).trans (ih h)
    · subst n; rfl

/-- A single sequence meets all first and second tests on all scales. -/
theorem choose_global :
    ∃ z : ∀ n, X n, (∀ n, z n ∈ d.choices n) ∧
      (∀ i, d.row i (z (d.lo i)) ≤ d.risk i^2) ∧
      (∀ i, d.cost i (z (d.lo i)) (z (d.hi i)) ≤ d.risk i) := by
  let z (n : ℕ) := (d.prefixes (n+1)).value n
  refine ⟨z,fun n => (d.prefixes (n+1)).valid _ (by omega),?_,?_⟩
  · exact fun i => (d.prefixes (d.lo i+1)).first i (by omega)
  · intro i
    have h := (d.prefixes (d.hi i+1)).second i (by omega)
    rw [d.prefix_persists _ _ ((d.order i).trans (Nat.lt_succ_self _))] at h
    exact h

end Data

end SidonLog.Global
