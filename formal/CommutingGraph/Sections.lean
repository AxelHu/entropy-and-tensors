import CommutingGraph.Incidence

/-! Endpoint fibers are subgroups, for any mixture of exact and quotient tests. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable {V : Type*} [DecidableEq V]

def stable (J N : Subgroup H) := ∀ x ∈ J, ∀ z ∈ N, x*z*x⁻¹ ∈ N

def inside (J : Subgroup H) (f : V → H) := ∀ i, f i ∈ J

def valid (J N : Subgroup H) (E F : Finset (V × V)) (f : V → H) :=
  inside J f ∧ holds ⊥ E f ∧ holds N F f

def accepts (J N : Subgroup H) (E F : Finset (V × V)) (f : V → H) (i : V) (x : H) :=
  x ∈ J ∧ atNode ⊥ E f i x ∧ atNode N F f i x

variable {N J : Subgroup H} {E F : Finset (V × V)} {f : V → H} {i j : V} {x y : H}

lemma inside_put : inside J (put f i x) ↔ inside J (put f i 1) ∧ x ∈ J := by
  constructor
  · intro h
    refine ⟨fun k => ?_,by simpa using h i⟩
    by_cases hk : k = i
    · simp [hk]
    simpa [put,hk] using h k
  · rintro ⟨h,hx⟩ k
    by_cases hk : k = i
    · simpa [hk] using hx
    simpa [put,hk] using h k

lemma valid_put : valid J N E F (put f i x) ↔ valid J N E F (put f i 1) ∧
    accepts J N E F f i x := by
  unfold valid accepts
  rw [inside_put,holds_iff,holds_iff (N:=N) (E:=F)]
  tauto

lemma accepts_put (he : ¬adj E i j) (hf : ¬adj F i j) :
    accepts J N E F (put f j y) i x ↔ accepts J N E F f i x := by
  unfold accepts
  rw [node_disjoint he,node_disjoint hf]

lemma stable_bot (J : Subgroup H) : stable J ⊥ := by
  intro x _ z hz
  rw [Subgroup.mem_bot] at hz
  simp [hz]

omit [DecidableEq V] in
lemma node_mul (h : stable J N) (hx : x ∈ J) (ha : atNode N E f i x)
    (hb : atNode N E f i y) : atNode N E f i (x*y) := by
  intro k hk he
  have hm := N.mul_mem (h x hx _ (hb k hk he)) (ha k hk he)
  convert hm using 1
  simp only [commutatorElement_def];group

omit [DecidableEq V] in
lemma node_inv (h : stable J N) (hx : x ∈ J) (ha : atNode N E f i x) :
    atNode N E f i x⁻¹ := by
  intro k hk he
  have hm := h _ (J.inv_mem hx) _ (N.inv_mem (ha k hk he))
  convert hm using 1
  simp only [commutatorElement_def];group

def choices (h : stable J N) (E F : Finset (V × V)) (f : V → H) (i : V) : Subgroup H where
  carrier := {x | accepts J N E F f i x}
  one_mem' := ⟨one_mem _,by intro k _ _;simp [commutatorElement_def],
    by intro k _ _;simp [commutatorElement_def]⟩
  mul_mem' ha hb := ⟨J.mul_mem ha.1 hb.1,
    node_mul (stable_bot _) ha.1 ha.2.1 hb.2.1,node_mul h ha.1 ha.2.2 hb.2.2⟩
  inv_mem' ha := ⟨J.inv_mem ha.1,node_inv (stable_bot _) ha.1 ha.2.1,node_inv h ha.1 ha.2.2⟩

omit [DecidableEq V] in
lemma choices_le (h : stable J N) (E F : Finset (V × V)) (f : V → H) (i : V) :
    choices h E F f i ≤ J := fun _ hx => hx.1

end CommutingGraph
