import GuardedDuality.Coalition

/-! # Syntactic privacy and reduction to a single test -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

structure Quiet (S : Set a.Role) : Prop where
  single : (axisSet S).Subsingleton
  sides : Disjoint (leftSet S) (rightSet S)
  hidden : ∀ i, revealed S i → ∀ n ∈ twisted S i,
    n ∉ exposed S i ∧ ∀ m ∈ a.can i, data m ∉ S

lemma axes_read {b c : Option I} (hb : b ∈ axisSet S) (hc : c ∈ axisSet S)
    (ne : b ≠ c) : Reads a.offer S :=
  fun _ _ h => two_axes (a.slope.injective.ne ne) (axis_agree h hb) (axis_agree h hc)

lemma clash {i : I} (hl : i ∈ leftSet S) (hr : i ∈ rightSet S) :
    Reads a.offer S := by
  intro x y h
  have e := right_agree h hr
  rw [shield,shield,left_agree h hl] at e
  exact add_right_cancel e

lemma uncovered {i : I} (v : revealed S i) {n : ℕ} (t : n ∈ twisted S i)
    (p : n ∈ exposed S i) : Reads a.offer S :=
  fun _ _ h => encrypted_agree h t v (digit_agree h p)

lemma solved {i : I} (v : revealed S i) {n : ℕ} (t : n ∈ twisted S i)
    {m : M} (u : m ∈ a.can i) (s : data m ∈ S) : Reads a.offer S := by
  intro x y h
  refine encrypted_agree h t v ?_
  obtain ⟨j,_,rfl⟩ := t
  have p := raw_agree h
  exact a.know i m u j.val j.isLt _ _ ⟨⟨p.2 _ v.1, fun r hr => p.1 r (v.2 r hr)⟩,p.1 m s⟩

lemma quiet_of_not_reads (h : ¬ Reads a.offer S) : Quiet S :=
  ⟨fun _ b _ c => Classical.byContradiction (fun ne => h (axes_read b c ne)),
    Set.disjoint_left.mpr (fun _ l r => h (clash l r)),fun _ v _ t =>
      ⟨fun p => h (uncovered v t p),fun _ u s => h (solved v t u s)⟩⟩

lemma twist_axis {i : I} {n : ℕ} (t : n ∈ twisted S i) : some i ∈ axisSet S := by
  obtain ⟨j,h,_⟩ := t
  exact .inr ⟨i,rfl,.inr (.inr ⟨j,h⟩)⟩

lemma Quiet.shift (q : Quiet S) {i : I} (v : revealed S i) {n : ℕ}
    (t : n ∈ twisted S i) : Shift (observations S) (a.digits i) n := by
  have unique (b) (hb : label b ∈ S) : b = i :=
    Option.some.inj (q.single (show some b ∈ axisSet S from .inr ⟨b,rfl,.inl hb⟩)
      (twist_axis t))
  obtain ⟨j,hj,e⟩ := t
  have inside (m) (s : data m ∈ S) : m ∈ a.must i := by
    by_contra z
    exact Set.disjoint_left.mp q.sides
      (show i ∈ leftSet S from .inr ⟨m,s,z,fun c => (q.hidden i v n ⟨j,hj,e⟩).2 m c s⟩)
      (.inr ⟨j,hj⟩)
  subst n
  intro δ
  obtain ⟨π,r⟩ := a.move i j.val j.isLt δ
  refine ⟨π,fun x => ⟨⟨fun m s => (r x).1.2 m (inside m s),fun b hb => ?_⟩,(r x).2⟩⟩
  rw [unique b hb]
  exact (r x).1.1

def Quiet.view (q : Quiet S) (b : Option I) (i : I) :
    View Ω I (I × Option M) K where
  raw := observations S
  refl x := ⟨fun m _ => (a.see m).refl x,fun r _ => (a.tag r).refl x⟩
  z := a.digits i
  slope := a.slope b
  left := leftSet S
  right := rightSet S
  need := a.keys i
  shown := shown S
  plain := exposed S i
  twist := twisted S i
  down := by
    rintro _ (⟨j,s,h⟩|⟨j,s,h⟩) _ l
    · exact .inl ⟨j,s,l.trans h⟩
    · exact .inr ⟨j,s,lt_of_le_of_lt l h⟩
  prev := by
    rintro _ ⟨j,t,rfl⟩ _ l
    exact .inr ⟨j,t,l⟩
  decideDigit := fun _ p _ ht => .inr (q.shift ((masksVisible _).mp p) ht)

lemma Quiet.no_read [Nonempty Ω] (q : Quiet S) (b : Option I) (i : I) :
    ¬ (q.view b i).reads := by
  rintro (t|⟨p,j,t,h⟩)
  · exact t q.sides
  have v := (masksVisible (S := S) i).mp p
  have kn := h.resolve_left (q.hidden i v j t).1
  obtain ⟨π,r⟩ := q.shift v t 1
  obtain ⟨x⟩ := ‹Nonempty Ω›
  have eq : a.digits i (π x) j = a.digits i x j := (kn _ _ (r x).1).symm
  rw [(r x).2.2] at eq
  exact one_ne_zero (add_left_cancel (eq.trans (add_zero _).symm))

end
end GuardedDuality.Channel.Panel
