import CircuitProof.Wing

/-! Repeated single-slot CS yields arbitrarily many leaves of each sign
for every colour except the initial pivot. Two successive pivots suffice
to increase the minimum; they must have different colours. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

def tally (f : J → C) (b : J → Bool) (c : C) (q : Bool) : ℕ :=
  Fintype.card {i : J // f i = c ∧ b i = q}

omit [Fintype C] in
lemma wing_bound (f : J → C) (b : J → Bool) (t : J) (c : C) (p : Bool) :
    #(({i | f i = c} : Finset J).erase t) ≤ tally (wingColour t f) (wingSign t b) c p := by
  let e : {i : J // f i = c ∧ i ≠ t} ↪
      {i : Wing t // wingColour t f i = c ∧ wingSign t b i = p} :=
    ⟨fun i ↦ ⟨(b i.val ^^ p,⟨i.val,i.property.2⟩),i.property.1,
      by simp [wingSign]⟩,
     fun {_ _} h ↦ Subtype.ext (congrArg (fun j ↦ j.val.2.val) h)⟩
  have h := Fintype.card_le_of_embedding e
  rw [Fintype.card_subtype] at h
  have a : ({i | f i = c} : Finset J).erase t = ({i | f i = c ∧ i ≠ t} : Finset J) := by
    ext; simp [and_comm]
  rw [a]
  exact h

omit [Fintype C] in
lemma wing_bound_other (f : J → C) (b : J → Bool) (t : J) (c : C) (p : Bool)
    (ne : f t ≠ c) :
    #{i | f i = c} ≤ tally (wingColour t f) (wingSign t b) c p := by
  simpa only [erase_eq_of_notMem (show t ∉ ({i | f i = c} : Finset J) by simp [ne])]
    using wing_bound f b t c p

omit [Fintype C] in
lemma wing_bound_all (f : J → C) (b : J → Bool) (t : J) (c : C) (p : Bool) :
    #{i | f i = c} ≤ tally (wingColour t f) (wingSign t b) c p + 1 := by
  by_cases ne : f t ≠ c
  · exact (wing_bound_other f b t c p ne).trans (Nat.le_succ _)
  · have h := wing_bound f b t c p
    rw [card_erase_of_mem (by simp [not_ne_iff.mp ne])] at h
    omega

omit [Fintype C] in
lemma total (f : J → C) (b : J → Bool) (c : C) :
    #{i | f i = c} = tally f b c true + tally f b c false := by
  have h := card_filter_add_card_filter_not (s := {i : J | f i = c}) (fun i ↦ b i = true)
  unfold tally
  rw [Fintype.card_subtype,Fintype.card_subtype]
  simpa [filter_filter] using h.symm

omit [Fintype C] in
lemma find_colour {c : C} {p : Bool} (h : 0 < tally f b c p) : ∃ j, f j = c := by
  obtain ⟨i,e,_⟩ := Fintype.card_pos_iff.mp h
  exact ⟨i,e⟩

def Stock (m : C) (n : ℕ) : Prop :=
  ∃ (I : Type) (_fin : Fintype I) (f : I → C) (b : I → Bool),
    Proves (paint f b) ∧ ∀ c, c ≠ m → ∀ p, n ≤ tally f b c p

lemma one (m : C) : Stock m 1 := by
  refine ⟨Wing m,inferInstance,_,_,wing (oriented C false) m,?_⟩
  intro c ne p
  refine le_trans ?_ (wing_bound_other id (fun _ ↦ false) m c p (Ne.symm ne))
  exact Finset.card_pos.mpr ⟨c,by simp⟩

lemma step {u : C} (h : Proves (paint f b)) (hit : 0 < tally f b u false) :
    ∃ (I : Type) (_fin : Fintype I) (g : I → C) (q : I → Bool), Proves (paint g q) ∧
      ∀ c p, tally f b c true + tally f b c false ≤ tally g q c p + 1 ∧
        (u ≠ c → tally f b c true + tally f b c false ≤ tally g q c p) := by
  obtain ⟨i,hi⟩ := find_colour hit
  refine ⟨Wing i,inferInstance,_,_,wing h i,fun c p ↦ ?_⟩
  rw [← total]
  exact ⟨wing_bound_all _ _ _ _ _,fun hu ↦ wing_bound_other _ _ _ _ _ (hi ▸ hu)⟩

private lemma boost {n a b c d e : ℕ} (pos : 0 < n) (ha : n ≤ a) (hb : n ≤ b)
    (hc : a+b ≤ c+1) (hd : a+b ≤ d+1) (he : c+d ≤ e+1)
    (extra : (a+b ≤ c ∧ a+b ≤ d) ∨ c+d ≤ e) : n+1 ≤ e := by omega

lemma pump {m : C} (u v : C) (hu : u ≠ m) (hv : v ≠ m) (ne : u ≠ v)
    {n : ℕ} (pos : 1 ≤ n) (stock : Stock m n) : Stock m (n+1) := by
  obtain ⟨I,fin,_,_,h,t⟩ := stock
  obtain ⟨I',fin',_,_,h',a⟩ := step h (pos.trans (t _ hu false))
  obtain ⟨I'',fin'',_,_,h'',b'⟩ := step h' ((pos.trans (t _ hv true)).trans
    ((Nat.le_add_right _ _).trans ((a _ false).2 ne)))
  refine ⟨I'',fin'',_,_,h'',fun c hc p ↦ ?_⟩
  apply boost pos (t _ hc true) (t _ hc false) (a _ true).1 (a _ false).1 (b' _ p).1
  by_cases E : v = c
  · exact Or.inl ⟨(a _ _).2 (E ▸ ne),(a _ _).2 (E ▸ ne)⟩
  · exact Or.inr ((b' _ _).2 E)

theorem stock (m : C) (size : 3 ≤ Fintype.card C) (n : ℕ) : Stock m (n+1) := by
  have h : 1 < #(univ.erase m) := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨u,hu⟩ := card_pos.mp ((by decide : 0 < 1).trans h)
  obtain ⟨v,hv,ne⟩ := exists_mem_ne h u
  induction n with
  | zero => exact one m
  | succ n ih =>
    exact pump u v (mem_erase.mp hu).1 (mem_erase.mp hv).1
      ne.symm (Nat.succ_pos _) ih

end
end CircuitProof
