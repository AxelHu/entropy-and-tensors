import GuardedDuality.Strips
import GuardedDuality.Actual

/-! # Assembly of the access structure from a priced five-variable panel -/
namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {I Ω K : Type} [Field K] [Fintype I] [Nonempty I]
  {a : Panel (Option Point) I Ω K} {raw : Option Point → ℕ} {aux : I → ℕ}

def works (a : Panel (Option Point) I Ω K) (i : I) (S : Finset Point)
    (x : Option Point) (u : ℝ) : Prop :=
  (∀ j ∈ S, some j ∈ a.must i) ∧ x ∈ a.can i ∧ u - 1 ≤ a.len i

structure Finished (a : Panel (Option Point) I Ω K) (raw : Option Point → ℕ)
    (aux : I → ℕ) (H : ℝ) (C : ℕ) : Prop where
  low : ∀ m, 1 ≤ raw m
  cap : ∀ m, raw m + Fintype.card I ≤ C
  fee : ∀ i, aux i + 2 ≤ C
  height : ∀ i, a.len i + 2 ≤ C
  masterCost : (raw none : ℝ) + Fintype.card I ≤ H + 128 - 1
  read : ∀ S j, j ∉ S → ∃ i, a.works i S (some j) (target 128 (S ∪ {j}) - target 128 S)
  whole : ∀ S, ∃ i, a.works i S none (H - target 128 S)
  flag : ∀ j, ∃ i, a.must i = ∅ ∧ aux i = 0 ∧ some j ∈ a.can i ∧ none ∈ a.can i ∧
    (4:ℝ) + ((raw (some j) : ℝ) + Fintype.card I) - a.len i ≤ 128
  outside : ∀ m, ∃ i, m ∉ a.must i ∧ m ∉ a.can i

variable {H : ℝ} {C : ℕ} {β : Type} [Fintype β]
  {e : a.Role → β} {g : Sheet β}

lemma price_insert {x : β} {T : Set β} (p : 0 ≤ g.k x) :
    g.price (insert x T) ≤ g.k x + g.price T := by
  by_cases h : x ∈ T
  · rw [Set.insert_eq_of_mem h]
    exact le_add_of_nonneg_left p
  simp only [Sheet.price]
  have q : x ∉ T.toFinset := by simpa
  rw [← Finset.sum_insert q]
  exact le_of_eq (Finset.sum_congr (by ext; simp) (fun _ _ => rfl))

omit [Nonempty I] in
lemma cheap_window (p : Priced a.offer (a.cost raw aux) e g) {i : I}
    (zero : a.must i = ∅) (free : aux i = 0) :
    g.price (e '' a.window i) ≤ 4 := by
  rw [window,zero,Finset.coe_empty,Set.image_empty,Set.union_empty,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  refine (price_insert (by rw [p.cost]; positivity)).trans ?_
  refine (add_le_add le_rfl (price_insert (by rw [p.cost]; positivity))).trans ?_
  rw [p.cost,p.cost,cost_of p]
  norm_num [cost,free]

lemma works.test [Nonempty Ω] (p : Priced a.offer (a.cost raw aux) e g)
    {i : I} {S : Finset Point} {x} {u}
    (w : a.works i S x u) :
    g.Test (slots (e ∘ fun j => data (some j)) S) {e (data x)} u := by
  refine Panel.test p i x w.2.1 ?_ w.2.2
  rintro _ ⟨j,h,rfl⟩
  exact ⟨data (some j),.inr ⟨_,w.1 _ h,rfl⟩,rfl⟩

lemma Finished.plan [Nonempty Ω] (s : a.Finished raw aux H C)
    (p : Priced a.offer (a.cost raw aux) e g) :
    g.Plan {e (data none)} (e ∘ fun j => data (some j)) (target 128) H 128 := by
  constructor
  · simp [target,Witness.h,Witness.test_empty]
  · simpa only [cost_of p,cost,Nat.cast_add] using s.masterCost
  · intro S j n
    obtain ⟨i,w⟩ := s.read S j n
    exact w.test p
  · intro S
    obtain ⟨i,w⟩ := s.whole S
    exact w.test p
  · intro j
    obtain ⟨i,z,n,x,y,w⟩ := s.flag j
    refine tagTest p i _ _ x y ?_
    rw [cost_of p,cost,Nat.cast_add]
    exact (sub_le_sub_right (add_le_add (cheap_window p z n) le_rfl) _).trans w

omit [Nonempty I] in
lemma Finished.costs (s : a.Finished raw aux H C) (n : 1 < C) :
    (∀ x, 1 ≤ a.cost raw aux x) ∧ (∀ x, a.cost raw aux x ≤ C) := by
  constructor
  · intro x
    cases x with
    | data m => exact le_trans (s.low m) (Nat.le_add_right ..)
    | _ => simp [cost]
  · intro x
    cases x with
    | data m => exact s.cap m
    | label i => exact s.fee i
    | plain i j =>
      have l := s.height i
      rw [cost]
      omega
    | twist i j =>
      have l := s.height i
      rw [cost]
      omega
    | _ => exact n.le

theorem Finished.achieve [Fintype Ω] [Nonempty Ω] [Fintype K]
    (s : a.Finished raw aux H C) (n : 1 < C) (q : Fintype.card K = 128)
    (pay : ∀ m, Pay (Fintype.card K) (raw m) (a.see m))
    (labels : ∀ i, Pay (Fintype.card K) (aux i) (a.tag i)) : Achievable 128 C := by
  letI : NeZero (2*C-1) := ⟨by omega⟩
  let c := Chart.carousel (a.cost raw aux) (s.costs n).1 (s.costs n).2 n.le
  have plan := s.plan (e := c.old) (g := c.sheet a.offer) (c.prices a.offer)
  refine c.realizes (H := H) q le_rfl n a.perfect a.solo ?_ (a.partner raw aux s.outside)
    ⟨axis none,rfl⟩ (fun j => data (some j)) ?_ (o := {c.old (data none)}) ?_
  · rw [← q]
    exact a.affordable pay labels
  · exact fun _ _ h => Option.some.inj (Role.data.inj h)
  · norm_num
    exact plan

end
end GuardedDuality.Channel.Panel
