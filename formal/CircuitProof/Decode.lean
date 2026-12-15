import CircuitProof.Checks

/-! A valid cut separates the three anchors. Each edge must contribute
one of its three incident nodes to every anchor's part. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof.Colouring
noncomputable section
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E]


def Colourable (l r : E → V) : Prop := ∃ col : V → Palette, ∀ e, col (l e) ≠ col (r e)

def request (l r : E → V) : Track (circ Colour) (binary (read (rows l r))) :=
  ask (read (rows l r)) Set.univ forbidden (fun _ ↦ false)

variable {l r : E → V} {S : Set (Site V E)}

lemma anchor (rel : Rel (read (rows l r)) S)
    (q : Covers Set.univ forbidden S → Pure Set.univ forbidden (fun _ ↦ false) S)
    (a b : Palette) (ha : core (anc a) ∈ S) (hb : core (anc b) ∈ S) : a = b := by
  have tie := ((rows_iff _).mp rel).1
  have allA := fun t ↦ (tie (anc a) none t).mp ha
  have allB := fun t ↦ (tie (anc b) none t).mp hb
  by_contra ne
  have cv : Covers Set.univ forbidden S := by
    rintro (_|c)
    · exact ⟨_,ha,Set.mem_univ _,rfl⟩
    · by_cases h : c = a
      · exact ⟨_,allB (some (some c)),Set.mem_univ _,by simp [forbidden,anc,h,ne]⟩
      · exact ⟨_,allA (some (some c)),Set.mem_univ _,by simp [forbidden,anc,h]⟩
  have e := (q cv).2.1.1 (a₁ := ⟨_,ha⟩) (a₂ := ⟨_,allA (some none)⟩) rfl
  have bad : (none : Tag) = some none := congrArg (fun z ↦ z.val.2) e
  contradiction

omit [Fintype E] [Fintype V] in
lemma meets (c : Palette) (i : core (anc c) ∈ S)
    (once : ∀ a, core (anc a) ∈ S → a = c)
    (e : E) (w : Six (flag S ∘ core) l r e) :
    core (vt (l e)) ∈ S ∨ core (vt (r e)) ∈ S ∨ core (ed e) ∈ S := by
  by_contra! bad
  have uniq : ∀ a, core (anc a) ∈ S ↔ a = c := fun a ↦ ⟨once a,fun h ↦ h.symm ▸ i⟩
  unfold Six at w
  rcases bad with ⟨h₁,h₂,h₃⟩
  fin_cases c <;> simp [flag,h₁,h₂,h₃,uniq] at w

omit [Fintype E] [Fintype V] in
lemma exists_third (a b : Palette) : ∃ c : Palette, c ≠ a ∧ c ≠ b := by
  revert a b; decide

theorem decode (h : Proves (request l r)) : Colourable l r := by
  have zero : ∀ j, read (rows l r) j (fun _ ↦ 0) = 0 := by simp [read]
  obtain ⟨K,fin,T,u,w⟩ := cut_of_proof _ zero h
  choose block hit un using fun i ↦ show ∃ k, core i ∈ T k ∧
      ∀ t, core i ∈ T t → t = k from u (core i) (Set.mem_univ _)
  let floor : Palette → K := fun c ↦ block (anc c)
  have only : ∀ c a, core (anc a) ∈ T (floor c) → a = c :=
    fun c a h ↦ anchor (w _).1 (w _).2 a c h (hit (anc c))
  have inj : Function.Injective floor := by
    intro a c eq
    exact only c a (eq ▸ (show core (anc a) ∈ T (floor a) from hit (anc a)))
  let col (i : Node V E) := Function.invFun floor (block i)
  have lab : ∀ a i, core i ∈ T (floor a) → a = col i := by
    intro a i h
    unfold col
    rw [← un i (floor a) h,Function.leftInverse_invFun inj a]
  refine ⟨fun v ↦ col (vt v),fun e bad ↦ ?_⟩
  obtain ⟨c,ha,hb⟩ := exists_third (col (vt (l e))) (col (ed e))
  have three := meets c (hit (anc c)) (only c) e
    (((rows_iff _).mp (w (floor c)).1).2 e)
  rcases three with h₁|h₂|h₃
  · exact ha (lab c _ h₁)
  · exact ha ((lab c _ h₂).trans bad.symm)
  · exact hb (lab c _ h₃)

end
end CircuitProof.Colouring
