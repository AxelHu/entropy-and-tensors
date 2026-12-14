import GuardedDuality.Quiet

/-! # Soundness and completeness of the guarded panel -/

namespace GuardedDuality.Channel.Panel
open scoped Classical
noncomputable section
open Role
variable {M I Ω K : Type} [Field K] {a : Panel M I Ω K} {S : Set a.Role}

structure Focus (S : Set a.Role) (b : Option I) (i : I) : Prop where
  dir : ∀ c ∈ axisSet S, c = b
  cell : ∀ t, some t ∈ axisSet S → t = i

lemma Quiet.choose [Nonempty I] (q : Quiet S) :
    ∃ b i, Focus S b i := by
  obtain ⟨j⟩ := ‹Nonempty I›
  by_cases h : (axisSet S).Nonempty
  · obtain ⟨b,hb⟩ := h
    cases b with
    | none =>
      exact ⟨none,j,fun _ hc => q.single hc hb,fun _ hc => (Option.some_ne_none _ (q.single hc hb)).elim⟩
    | some i =>
      exact ⟨some i,i,fun _ hc => q.single hc hb,fun _ hc => Option.some.inj (q.single hc hb)⟩
  · exact ⟨none,j,fun c hc => (h ⟨c,hc⟩).elim,fun t ht => (h ⟨_,ht⟩).elim⟩

lemma Quiet.to_agree {b : Option I} {i : I} (q : Quiet S) (p : Focus S b i)
    {d e : K} {x y : Cash M I Ω K} (h : (q.view b i).SameView d x e y) :
    Agree a.offer S (d,x) (e,y) := by
  have u (c) (hc : c ∈ axisSet S) :
      a.axisValue c (d,x) = a.axisValue c (e,y) := by
    rw [p.dir c hc]
    exact h.global
  intro r s
  cases r with
  | data m =>
    refine ⟨h.raw.1 m s,show a.addenda m (d,x) = a.addenda m (e,y) from ?_⟩
    funext t
    by_cases w : m ∈ a.must t
    · simp only [addenda,if_pos w]
      exact h.mask (t,some m) (show data m ∈ S ∧ m ∈ a.must t from ⟨s,w⟩)
    by_cases z : m ∈ a.can t
    · simp [addenda,w,z]
    simp only [addenda,if_neg w,if_neg z]
    exact h.left t (.inr ⟨m,s,w,z⟩)
  | label t =>
    exact ⟨⟨h.raw.2 t s,h.mask (t,none) s⟩,u (some t) (.inr ⟨t,rfl,.inl s⟩)⟩
  | axis c => exact u c (.inl s)
  | unlock t => exact h.left t (.inl s)
  | guard t => exact h.right t (.inl s)
  | plain t j =>
    have c : some t ∈ axisSet S := .inr ⟨t,rfl,.inr (.inl ⟨j,s⟩)⟩
    refine ⟨u _ c,show a.segment t (j.val+1) (d,x) = a.segment t (j.val+1) (e,y) from ?_⟩
    have w := p.cell t c
    subst t
    funext n
    exact h.plain n.val (.inl ⟨j,s,Nat.le_of_lt_succ n.isLt⟩)
  | twist t j =>
    have c : some t ∈ axisSet S := .inr ⟨t,rfl,.inr (.inr ⟨j,s⟩)⟩
    have w := p.cell t c
    subst t
    refine ⟨⟨⟨u _ c,h.right i (.inr ⟨j,s⟩)⟩,
      show a.segment i j.val (d,x) = a.segment i j.val (e,y) from ?_⟩,
      h.twist j.val ⟨j,s,rfl⟩⟩
    funext n
    exact h.plain n.val (.inr ⟨j,s,n.isLt⟩)

theorem Quiet.hides [Nonempty Ω] [Nonempty I] (q : Quiet S) : Hides a.offer S := by
  obtain ⟨b,i,f⟩ := q.choose
  intro d e
  obtain ⟨π,p⟩ := (q.view b i).hide (q.no_read b i) d e
  exact ⟨π,fun x => q.to_agree f (p x)⟩

theorem perfect [Nonempty Ω] [Nonempty I] (a : Panel M I Ω K) :
    Perfect a.offer := by
  intro S
  exact or_iff_not_imp_left.mpr fun h => (quiet_of_not_reads h).hides

theorem quiet_iff [Nonempty Ω] [Nonempty I] : Quiet S ↔ Hides a.offer S :=
  ⟨Quiet.hides,fun h => quiet_of_not_reads fun r => incompatible r h⟩

end
end GuardedDuality.Channel.Panel
