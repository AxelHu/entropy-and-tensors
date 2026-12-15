import LerayColours.Pivot
import LerayColours.Sequences

/-! Factor restriction through a final subfamily with acyclic fibres. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Van.channel (hQ : Middle Q) (h : Initial P Q) (i : Initial P R)
    (sub : Q ⊆ R) (up : ∀ ⦃s t⦄, s ⊆ t → s ∈ Q → t ∈ R → t ∈ Q)
    (hv : Van a R n) (hw : Van a (Q \ P) (n+1)) : Van a P n := by
  refine Van.through hQ h ?_ hw
  intro u c d z
  refine (hv u (c.mono sub) d ?_).restrict i
  intro t ht
  by_cases h' : t ∈ Q
  · exact z _ h'
  exact a.vac fun _ _ => c.out fun e => h' (up (erase_subset _ _) e ht)

lemma Van.zero (a : Arrow V k) (n : ℕ) : Van a ∅ n :=
  fun f cf _ _ => ⟨f,cf,fun _ hs => hs.elim⟩

lemma Van.by_level {W : Type*} [DecidableEq W] (π : Finset V → Finset W)
    (hp : Monotone π) (I : Finset (Finset W))
    (hR : Middle R) (full : ∀ s ∈ R, π s ∈ I)
    (hv : ∀ A ∈ I, Van a {s | s ∈ R ∧ π s = A} n) : Van a R n := by
  induction I using Finset.strongInductionOn generalizing R with
  | _ I ih =>
    rcases eq_empty_or_nonempty I with rfl|he
    · rw [show R = ∅ from Set.eq_empty_of_forall_notMem (fun s h => notMem_empty _ (full s h))]
      exact Van.zero _ _
    obtain ⟨A,hA,hm⟩ := exists_min_image I Finset.card he
    let L : Family V := {s | s ∈ R ∧ π s = A}
    have hi : Initial L R := by
      refine ⟨fun _ e => e.1,?_⟩
      intro s t hst hs ht
      exact ⟨hs,eq_of_subset_of_card_le ((show π s ⊆ π t from hp hst).trans
        (subset_of_eq ht.2)) (hm _ (full _ hs))⟩
    apply Van.glue hR hi (hv _ hA)
    apply ih _ (erase_ssubset hA) (hR.final hi)
    · intro s hs
      exact mem_erase.mpr ⟨fun e => hs.2 ⟨hs.1,e⟩, full _ hs.1⟩
    intro B hB
    have hn := (mem_erase.mp hB).1
    have h' : {s | s ∈ R \ L ∧ π s = B} = {s | s ∈ R ∧ π s = B} := by
      ext s
      exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,
        fun w => hn (e.2.symm.trans w.2)⟩,e.2⟩⟩
    rw [h']
    exact hv _ (mem_of_mem_erase hB)

end LerayColours
