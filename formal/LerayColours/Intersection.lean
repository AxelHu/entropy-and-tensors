import LerayColours.Supports

/-! Subadditivity for upward families; equivalently, the Kalai–Meshulam union inequality. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

variable [Fintype V] {X Y Z : Finset V}

lemma Regular.combine {X Y : Finset V} {P Q : Family V}
    (hx : Uses X P) (hy : Uses Y Q)
    (hp : Upper P) (hq : Upper Q) (ha : Regular k P d) (hb : Regular k Q m) :
    Regular k (P ∩ Q) (d+m) := by
  by_cases hd : Disjoint X Y
  · exact Regular.disjoint hx hy hd hp hq ha hb
  obtain ⟨x,hx',hy'⟩ := not_disjoint_iff.mp hd
  apply Regular.share x hp hq
  · exact Regular.combine hx (hy.zero_at x) hp (hq.off x) ha (hb.zero_at hq x)
  exact Regular.combine (hx.one_at x) hy (hp.on x) hq (ha.one_at hp x) hb
termination_by #X + #Y
decreasing_by
  · have := card_lt_card (erase_ssubset hy')
    omega
  have := card_lt_card (erase_ssubset hx')
  omega

lemma Regular.inter (hp : Upper P) (hq : Upper Q) (ha : Regular k P d) (hb : Regular k Q m) :
    Regular k (P ∩ Q) (d+m) := by
  have h (R : Family V) : Uses univ R := by
    intro s t he
    rw [show s = t from Finset.ext (fun x => he x (mem_univ x))]
  exact Regular.combine (h P) (h Q) hp hq ha hb

omit [Fintype V] in
lemma Regular.full (k : Type*) [Field k] : Regular k (Set.univ : Family V) 0 := by
  intro X
  rw [Set.univ_inter]
  rcases eq_empty_or_nonempty X with rfl|⟨x,hx⟩
  · intro a n hn f cf df _
    refine ⟨0,fun _ he => (he rfl).elim,fun s hs => ?_⟩
    rw [show s = ∅ from subset_empty.mp hs,df.miss (by simp [hn.ne])]
    simp [Arrow.δ]
  exact Toggle.bound (Lower.box X).middle (x:=x)
    (fun s => by simp [insert_subset_iff,hx]) k 0

def tests (T : Finset V) {W : Type*} (F : V → Family W) : Family W :=
  {s | ∀ i ∈ T, s ∈ F i}

omit [Fintype V] in
lemma test_bound {W : Type*} [DecidableEq W] [Fintype W] (T : Finset V) (F : V → Family W)
    (h : ∀ i ∈ T, Upper (F i) ∧ Regular k (F i) d) :
    Upper (tests T F) ∧ Regular k (tests T F) (#T * d) := by
  induction T using Finset.induction_on with
  | empty =>
    rw [show tests ∅ F = Set.univ by ext; simp [tests],card_empty,zero_mul]
    exact ⟨fun _ _ _ _ => trivial,Regular.full k⟩
  | @insert x T hx ih =>
    obtain ⟨hp,ha⟩ := h _ (mem_insert_self _ _)
    obtain ⟨hq,hb⟩ := ih (fun i hi => h i (mem_insert_of_mem hi))
    rw [show tests (insert x T) F = tests T F ∩ F x by ext; simp [tests,and_comm],
      card_insert_of_notMem hx,add_mul,one_mul]
    exact ⟨hq.inter hp,Regular.inter hq hp hb ha⟩

#print axioms Regular.inter

end LerayColours
