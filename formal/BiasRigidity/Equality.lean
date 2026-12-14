import BiasRigidity.Transfer
import BiasRigidity.Increment

/-! To test a slot S, first release every slot not containing S.
A vanishing fiber before releasing S forces the S coefficient to
vanish for arbitrary values of all the disjoint slots. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable [Fintype κ] [∀ i, Fintype (X i)] [∀ s, Fintype (H s)]

omit [Fintype κ] [∀ i, Fintype (X i)] [∀ s, Fintype (H s)] in
lemma zero_other (hf : Realizes F) (t : Slot κ) {i j : κ} (hne : j ≠ i)
    (hj : j ∈ t.val) (z : ∀ i, X i) : F t (input i 0 z) = 0 := by
  let x := input i 0 z
  have he : input j x 0 = x := by
    funext k;by_cases hk : j = k
    · subst k;simp [x,input,hne.symm]
    simp [input,hk]
  let l := packHom (fun y => F t (input j x y)) ((hf t).1 j hj x)
  exact (congrArg (F t) he.symm).trans (map_zero l)

lemma inactive (hp : Form P) (hf : Realizes F) (χ : AddChar A ℂ)
    (he : bias χ (fun x => P (assemble F x)) = bias χ P)
    (s : Slot κ) (hs : 2 ≤ s.val.card) (y : ∀ t, H t) (v : H s) :
    χ (P (y+Pi.single s v)) = χ (P y) := by
  obtain ⟨i,hi⟩ := s.property
  obtain ⟨j,hj,hji⟩ := Finset.exists_mem_ne hs i
  let D := Finset.univ.filter (fun t : Slot κ => ¬ s.val ⊆ t.val)
  have hd : ∀ t : Slot κ, t ∈ D ↔ ¬ s.val ⊆ t.val := by intro t;simp [D]
  have hns : s ∉ D := fun h => (hd s).mp h (Finset.Subset.refl _)
  let x : (∀ i, X i) × (∀ t, H t) := (0,strip s.val y)
  have hzero : ∀ z, χ (P (assign F D (sweep i x z))) = 1 := by
    intro z
    rw [uncovered hp s i,χ.map_zero_eq_one]
    · intro t ht
      have hn : t ∉ D := fun h => (hd _).mp h ht
      simp only [assign,if_neg hn,sweep,x]
      exact zero_other hf t hji (ht hj) z.1
    · intro t ht hdis
      have h : t ∈ D := (hd _).mpr fun h => ht (h hi)
      simp [assign,h,sweep,x,incident,ht,strip,hdis]
  let z : (∀ i, X i) × (∀ t, H t) := (0,Pi.single s v)
  have hz : assign F (insert s D) (sweep i x z) = strip s.val y + Pi.single s v := by
    funext t
    by_cases h : t = s
    · subst t
      simp [assign,sweep,x,z,incident,hi,strip,Finset.nonempty_iff_ne_empty.mp s.property]
    by_cases ht : s.val ⊆ t.val
    · have hn : t ∉ D := fun h => (hd _).mp h ht
      have hd' : ¬Disjoint s.val t.val := fun h => Finset.disjoint_left.mp h hi (ht hi)
      simp only [assign,Finset.mem_insert,h,hn,or_self,if_false,sweep,x,z,strip,
        Pi.add_apply,Pi.single_eq_of_ne h,if_neg hd',add_zero]
      exact zero_other hf t hji (ht hj) 0
    have hm := (hd t).mpr ht
    by_cases hit : i ∈ t.val
    · have hd' : ¬Disjoint s.val t.val := fun q => Finset.disjoint_left.mp q hi hit
      simp [assign,hm,sweep,x,z,incident,hit,strip,hd',h]
    simp [assign,hm,sweep,x,z,incident,hit,h]
  have h := transfer hp hf χ he hns hi x hzero z
  rw [hz,←increment hp] at h
  rw [←sub_add_cancel (P (y+Pi.single s v)) (P y),χ.map_add_eq_mul,h,one_mul]

#print axioms inactive

end
end BiasRigidity
