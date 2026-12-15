import PricedCover.Columns

/-! The exact weight enumerator of additive covers gives the first moment. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable {Q : ℕ}

lemma Gauge.dominates {x : Point p m Q I V} {a b : Labels m I V}
    (h : Gauge (numbers a) x)
    (d : ∀ i v j, dv p (numbers b i v) ((x i (v,j)).val:ℤ)) : b ≤ a := by
  intro i v
  by_contra! bad
  have l : numbers a i v < numbers b i v := bad
  obtain ⟨j,n⟩ := (h i v).2 (l.trans_le (Nat.le_of_lt_succ (b i v).isLt))
  exact n ((d i v j).weaken l)

lemma Gauge.unique {x : Point p m Q I V} {a b : Labels m I V}
    (h : Gauge (numbers a) x) (l : Gauge (numbers b) x) : a = b :=
  le_antisymm (l.dominates fun i v => (h i v).1) (h.dominates fun i v => (l i v).1)

variable [NeZero p] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
lemma stratum_unique :
    (Set.univ : Set (Labels m I V)).PairwiseDisjoint
      (fun a => stratum p m Q (numbers a)) := by
  intro a _ b _ h
  apply Finset.disjoint_left.mpr
  intro x u v
  exact h (Gauge.unique (x:=x) (a:=a) (b:=b) (mem_filter.mp u).2 (mem_filter.mp v).2)

lemma gauge_cover (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ e, c e ≤ m)
    (x : Point p m Q I V) (h : x ∈ silence p m (blow Q c)) :
    ∃ a : Labels m I V, AddCover c (numbers a) ∧ Gauge (numbers a) x := by
  obtain ⟨a,ha⟩ := gauge_exists hp x
  obtain ⟨b,hb,hx⟩ := tile_cover hp c hc x h
  have le : b ≤ a := ha.dominates fun i v j =>
    (tested _ (Nat.le_of_lt_succ (b i v).isLt) _ hp).mp
      ((coord_iff _ _).mp ((mem_filter.mp hx).2 i) (v,j))
  exact ⟨a,fun u => (hb u).trans
    (sum_le_sum fun i _ => show numbers b i (u i) ≤ numbers a i (u i)
      from le i (u i)),ha⟩

def goodTypes (m : ℕ) (c : (I → V) → ℕ) := univ.filter fun a : Labels m I V =>
  AddCover c (numbers a)

def enumerator (p m Q : ℕ) (c : (I → V) → ℕ) :=
  ∑ a ∈ goodTypes m c, ∏ i, ∏ v, colWeight p m Q (a i v).val

lemma decompose_silence (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ e, c e ≤ m) :
    silence p m (blow Q c) =
    (goodTypes m c).biUnion (fun a => stratum p m Q (numbers a)) := by
  ext x
  constructor
  · intro h
    obtain ⟨a,h₁,ha⟩ := gauge_cover hp c hc x h
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,h₁⟩,
      mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  intro h
  obtain ⟨a,ha,hx⟩ := mem_biUnion.mp h
  have g : Gauge (numbers a) x := (mem_filter.mp hx).2
  have q := tile_silent hp c (g.tile hp (fun i v => Nat.le_of_lt_succ (a i v).isLt))
    (mem_filter.mp ha).2
  exact mem_filter.mpr ⟨mem_univ _,fun z => congrFun q z⟩

theorem silence_exact (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ e, c e ≤ m) :
    (silence p m (blow Q c)).card = enumerator p m Q c := by
  rw [decompose_silence hp c hc, card_biUnion (stratum_unique.subset (Set.subset_univ _)),
    enumerator]
  exact sum_congr rfl fun a _ => stratum_size (Q:=Q) hp a

theorem first_moment (hp : p.Prime) (c : (I → V) → ℕ) (hc : ∀ e, c e ≤ m) (i : I) :
    ∑ z : Tags p m I (V × Fin Q), (quiet i (fixed (blow Q c) z)).card =
      enumerator p m Q c * Fintype.card (Tags p m I (V × Fin Q)) := by
  rw [average_character,silence_exact hp c hc]

end
end PricedCover
