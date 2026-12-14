import OddCyclic.Orbit

/-! # The cardinality comparison for an odd affine orbit -/
namespace OddCyclic
noncomputable section
variable {L W : Type*} [CommGroup L] [AddCommGroup W] (f : L → W)

def evalAt (x : L) : shifts f →+ W :=
  AddMonoidHom.mk' (fun r => (r.val (base f)).val x) (fun _ _ => rfl)

lemma eval_shift (x s : L) : evalAt f x (T f s - 1) = f (x*s)-f x := rfl

lemma eval_mem {U : AddSubgroup W} {P : Subgroup L} (e : f 1=0)
    (h : ∀ s ∈ P, f s ∈ U) :
    aug (T f) P ≤ U.comap (evalAt f 1) := by
  apply aug_le
  intro s hs
  change evalAt f 1 (T f s - 1) ∈ U
  change f (1*s)-f 1 ∈ U
  rw [one_mul,e,sub_zero]
  exact h s hs

lemma eval_detect (e : f 1=0) (act : ∀ x, ∃ a : W →+ W, ∀ y, f (x*y)=f x+a (f y))
    (P Q : Subgroup L)
    {r t : shifts f} (hr : r ∈ aug (T f) P ⊔ aug (T f) Q)
    (ht : t ∈ aug (T f) P ⊔ aug (T f) Q)
    (eq : evalAt f 1 r = evalAt f 1 t) : r=t := by
  apply cyclicVector
  apply Subtype.ext
  funext x
  obtain ⟨a,ha⟩ := act x
  let K := (evalAt f x).eqLocus (a.comp (evalAt f 1))
  have le (S : Subgroup L) : aug (T f) S ≤ K := by
    apply aug_le
    intro s _
    change evalAt f x (T f s - 1) = a (evalAt f 1 (T f s - 1))
    rw [eval_shift,eval_shift,one_mul,e,sub_zero,ha,add_sub_cancel_left]
  have h : aug (T f) P ⊔ aug (T f) Q ≤ K := sup_le (le P) (le Q)
  have hr' : evalAt f x r=a (evalAt f 1 r) := h hr
  have ht' : evalAt f x t=a (evalAt f 1 t) := h ht
  exact hr'.trans ((congrArg a eq).trans ht'.symm)

theorem affineCard [Finite L] [Finite W] (P Q : Subgroup L) (U : AddSubgroup W)
    (top : P ⊔ Q = ⊤) (odd : Odd (Nat.card L))
    (two : Function.Injective (fun w : W => w+w))
    (e : f 1=0) (act : ∀ x, ∃ a : W →+ W, ∀ y, f (x*y)=f x+a (f y))
    (hp : ∀ s ∈ P, f s ∈ U) (hq : ∀ s ∈ Q, f s ∈ U) :
    Nat.card (Set.range f) ≤ Nat.card U := by
  let F := aug (T f) P ⊔ aug (T f) Q
  have hii : F ≤ U.comap (evalAt f 1) :=
    sup_le (eval_mem f e hp) (eval_mem f e hq)
  let j : F → U := fun r => ⟨evalAt f 1 r,hii r.property⟩
  have inj : Function.Injective j := fun r t h =>
    Subtype.ext (eval_detect f e act P Q r.property t.property (congrArg Subtype.val h))
  have sub : ∀ v ∈ Set.range (T f), evalAt f 1 v ∈ Set.range f := by
    rintro _ ⟨s,rfl⟩
    exact ⟨1*s,rfl⟩
  let k : Set.range (T f) → Set.range f := fun v => ⟨evalAt f 1 v,sub v v.property⟩
  have surj : Function.Surjective k := by
    rintro ⟨w,s,rfl⟩
    refine ⟨⟨T f s,s,rfl⟩,Subtype.ext ?_⟩
    change f (1*s)=f s
    rw [one_mul]
  exact (Nat.card_le_card_of_surjective k surj).trans
    ((aug_card (T f) P Q top odd (shiftsTwo f two)).trans
      (Nat.card_le_card_of_injective j inj))

end
end OddCyclic
