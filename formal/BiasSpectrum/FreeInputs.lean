import BiasSpectrum.Pullback

/-! Arbitrary finite abelian inputs can be replaced by free modules over
any positive exponent of the target, with no change in output law. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Free
variable {n : κ → ℕ}

def cover [Fintype A] (ann : ∀ z : A, N • z = 0) :
    (Fin (Fintype.card A) → ZMod N) →+ A := by
  letI := AddCommGroup.zmodModule ann
  exact packHom (fun a => ∑ j, a j • (Fintype.equivFin A).symm j)
    (fun x y => by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib])

omit [NeZero N] in
lemma cover_surjective [Fintype A] (ann : ∀ z : A, N • z = 0) :
    Function.Surjective (cover ann) := by
  letI := AddCommGroup.zmodModule ann
  intro z
  refine ⟨Pi.single (Fintype.equivFin A z) 1,?_⟩
  change (∑ j, (Pi.single (Fintype.equivFin A z) (1 : ZMod N) : Fin (Fintype.card A) → ZMod N) j •
    (Fintype.equivFin A).symm j) = z
  rw [Finset.sum_eq_single (Fintype.equivFin A z)]
  · simp
  · intro i _ hi;simp [Pi.single_eq_of_ne hi]
  simp

variable {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]

lemma change_exponent {q : ℕ} [NeZero q] (hd : N ∣ q)
    (ann : ∀ z : A, N • z = 0) {s : Slot κ} {u : Data q n → A}
    (hu : Atom s u) : ∃ v : Data N n → A, Atom s v ∧ law v = law u := by
  have hr := reduce_surjective hd n
  obtain ⟨v,hv,he⟩ := hu.factor hr (fun _ _ h =>
    same_value_general hd (t:=s.val) (u:=u) ann hu h)
  have h : (fun x => v (push (reduce hd n) x)) = u := funext he
  exact ⟨v,hv,by rw [←law_pullback _ (push_surjective hr) v,h]⟩

theorem free_inputs (ann : ∀ z : A, N • z = 0) {s : Slot κ} {f : (∀ i, X i) → A}
    (hf : Atom s f) :
    ∃ (n : κ → ℕ) (v : Data N n → A), Atom s v ∧ law v = law f := by
  let q := N * ∏ i, Fintype.card (X i)
  haveI : NeZero q := ⟨mul_ne_zero (NeZero.ne N)
    (Finset.prod_ne_zero_iff.mpr fun i _ => Fintype.card_ne_zero)⟩
  have ha : ∀ i, ∀ z : X i, q • z = 0 := by
    intro i z
    have h : Fintype.card (X i) ∣ q := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun j => Fintype.card (X j)) (Finset.mem_univ i)) N
    obtain ⟨k,hk⟩ := h
    rw [hk,mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero]
  let n := fun i => Fintype.card (X i)
  let d : ∀ i, Source q n i →+ X i := fun i => cover (ha i)
  obtain ⟨v,hv,he⟩ := change_exponent (n:=n) (dvd_mul_right N (∏ i, Fintype.card (X i)))
    ann (hf.pull d)
  exact ⟨n,v,hv,he.trans (law_pullback (push d) (push_surjective fun i =>
    cover_surjective (ha i)) f)⟩

#print axioms free_inputs
end Free

end
end BiasSpectrum
