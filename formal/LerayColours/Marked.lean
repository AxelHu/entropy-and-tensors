import LerayColours.Fibre

/-! Simultaneous good deletions: colour separation, followed by elimination of the failed fibres. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]
  {K : Family V} {T X S : Finset V} {i j : V} {r u : Finset (Grid V)}

lemma nonface_bound {d : ℕ} (h : Lower K) (hr : Regular k K d) : Regular k Kᶜ (d+1) := by
  intro Z
  have hu : Bound k (box Z) (d+1) := by
    have hb := Regular.full (V:=V) k Z
    rw [Set.univ_inter] at hb
    exact hb.mono (Nat.zero_le _)
  have he : Kᶜ ∩ box Z = box Z \ (K ∩ box Z) := by ext; simp; tauto
  rw [he]
  exact Bound.right (Lower.box Z).middle (h.initial _) hu (hr Z)

variable [Fintype V] {d n : ℕ}

lemma core_bound (h : Lower K) (hr : Regular k K d) (ht : T ⊆ X) :
    Bound k (core K T X) (#T*(d+1)) := by
  intro a m hm
  have hh : Initial (core K T X) (diagonal K T X) :=
    ⟨fun _ hs => diag_sub h hs,fun _ _ e hs ht' => (h.first T X).2 e hs.1 ht'⟩
  refine Van.channel (h.diag T X) hh (h.first T X) (fun _ hs => hs.1)
    (fun _ _ e hs ht' => ⟨ht',hs.2.trans e⟩)
    (allRows_bound h (nonface_bound h hr) T X a m hm) ?_
  exact Van.by_level (high T) (high_mono T) univ ((h.diag T X).final hh)
    (fun _ _ => mem_univ _) (fun S _ => bad_acyclic h ht S _ _)

theorem marked_van (h : Lower K) (hr : Regular k K d)
    (ht : T ⊆ X) (hne : T.Nonempty) (hn : #T*(d+2) < n + #T*#T)
    (a : Arrow V k) : Van a (marked K T X) n := by
  have hc := core_bound h hr ht
  rw [core_eq h hne X] at hc
  refine (panel T).descend hc ?_ a
  have := marks_card T
  rw [show d+2 = d+1+1 from rfl,mul_add,mul_one] at hn
  omega

#print axioms marked_van

end LerayColours
