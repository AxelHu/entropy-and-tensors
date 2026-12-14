import LayerCriterion.Resolves

/-! Simultaneous comparison of possibly infinitely generated coordinate ideals. -/
namespace LayerCriterion.Profile
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι : Type*}

def Over (I J : Ideal R) (s : R) : Prop := ∀ x ∈ J, s*x ∈ I

lemma reflex (I : Ideal R) (s : R) : Over I I s := fun _ h => I.mul_mem_left _ h
lemma step {s t : R} {I J K : Ideal R} (h : Over I J s) (k : Over J K t) :
    Over I K (s*t) := fun x hx => by rw [mul_assoc];exact h _ (k x hx)

lemma rank_ideal (hm : m.IsPrime) (h : Resolves m) (J : ι → Ideal R)
    (S : Finset ι) (ne : S.Nonempty) :
    (∃ i ∈ S, ∃ s ∉ m, ∀ j ∈ S, Over (J i) (J j) s) ∧
    (∃ i ∈ S, ∃ s ∉ m, ∀ j ∈ S, Over (J j) (J i) s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at ne
  | @insert i S _ ih =>
    by_cases e : S.Nonempty
    · obtain ⟨⟨a,ha,s,ns,L⟩,⟨b,hb,t,nt,M⟩⟩ := ih e
      constructor
      · rcases compare h (J i) (J a) with ⟨r,nr,u⟩|⟨r,nr,u⟩
        · refine ⟨i,mem_insert_self ..,r*s,hm.mul_notMem nr ns,fun j hj => ?_⟩
          rcases mem_insert.mp hj with rfl|p
          · exact reflex _ _
          exact step u (L _ p)
        · refine ⟨a,mem_insert_of_mem ha,r*s,hm.mul_notMem nr ns,fun j hj => ?_⟩
          rcases mem_insert.mp hj with rfl|p
          · exact step u (reflex _ _)
          exact step (reflex _ _) (L _ p)
      · rcases compare h (J i) (J b) with ⟨r,nr,u⟩|⟨r,nr,u⟩
        · refine ⟨b,mem_insert_of_mem hb,t*r,hm.mul_notMem nt nr,fun j hj => ?_⟩
          rcases mem_insert.mp hj with rfl|p
          · exact step (reflex _ _) u
          exact step (M _ p) (reflex _ _)
        · refine ⟨i,mem_insert_self ..,t*r,hm.mul_notMem nt nr,fun j hj => ?_⟩
          rcases mem_insert.mp hj with rfl|p
          · exact reflex _ _
          exact step (M _ p) u
    · rw [not_nonempty_iff_eq_empty.mp e]
      constructor <;> exact ⟨i,by simp,1,hm.one_notMem,fun j hj => by
        have z : j = i := by simpa using hj
        rw [z];exact reflex _ _⟩

lemma thin (hm : m.IsPrime) (h : Resolves m) (S : Finset ι) (ne : S.Nonempty)
    (a : ι → R) :
    ∃ i ∈ S, ∃ t ∉ m, ∃ u : ι → R, u i = t ∧ ∀ j ∈ S, t * a i = u j * a j := by
  classical
  obtain ⟨i,hi,t,nt,k⟩ :=
    (rank_ideal hm h (fun i => Ideal.span {a i}) S ne).2
  have u (j : ι) : ∃ b : R, j ∈ S → t * a i = b * a j := by
    by_cases e : j ∈ S
    · obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp
        (k j e _ (Ideal.mem_span_singleton.mpr dvd_rfl))
      exact ⟨b,fun _ => by rw [hb,mul_comm]⟩
    exact ⟨0,fun z => (e z).elim⟩
  choose b hb using u
  refine ⟨i,hi,t,nt,Function.update b i t,by simp,fun j hj => ?_⟩
  by_cases p : j = i
  · subst j;simp
  rw [Function.update_of_ne p,hb j hj]

end
end LayerCriterion.Profile
