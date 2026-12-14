import CatalyticCodes.GraphFactors
import CatalyticCodes.GraphWeights

/-! # Pairing systems on the recovered orthogonal summands -/

open scoped BigOperators
namespace CatalyticCodes.GraphSplitSystems

open GraphCoefficients GraphIsometry GraphFactors

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A : V → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
variable {X Y : V → Type*}
variable (S : System G A) (f : ∀ i, X i × Y i ≃ A i)

def CrossOrthogonal : Prop :=
  ∀ i j (h : G.Adj i j), ∀ a ∈ CatalyticCodes.first (f i), ∀ b ∈ CatalyticCodes.second (f j),
    S.edge i j h a b = 1

private def restrictPair {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (b : M →+ AddChar N ℂ) (P : AddSubgroup M) (Q : AddSubgroup N) :
    P →+ AddChar Q ℂ where
  toFun x := (b x.val).compAddMonoidHom Q.subtype
  map_zero' := by ext; simp
  map_add' := by intro a d; ext; simp [AddChar.add_apply]

private theorem perfect_of_two_injections {M N : Type*}
    [AddCommGroup M] [AddCommGroup N] [Fintype M] [Fintype N]
    (f : M →+ AddChar N ℂ) (g : N →+ AddChar M ℂ)
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Bijective f := by
  classical
  have h₁ := Fintype.card_le_of_injective g hg
  have h₂ := AddChar.card_addChar_le (G := M) (R := ℂ)
  have h₃ := AddChar.card_addChar_le (G := N) (R := ℂ)
  have h₄ := Fintype.card_le_of_injective f hf
  exact (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf,le_antisymm h₄ (h₃.trans (h₁.trans h₂))⟩

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] in
private theorem first_inj (cross : CrossOrthogonal S f) (i j : V) (h : G.Adj i j) :
    Function.Injective (restrictPair (S.edge i j h).toAddMonoidHom (firstSub f i) (firstSub f j)) := by
  intro x y hxy
  apply Subtype.ext
  apply (S.edge i j h).injective
  ext a
  obtain ⟨u,v,rfl⟩ := generated_cover f j a
  have hh := congrFun (congrArg DFunLike.coe hxy) u
  change S.edge i j h x.val u.val = S.edge i j h y.val u.val at hh
  simp only [AddChar.map_add_eq_mul, generated_orthogonality S f cross i j h x v,
    generated_orthogonality S f cross i j h y v,mul_one,hh]

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (A i)] in
private theorem second_inj (cross : CrossOrthogonal S f) (i j : V) (h : G.Adj i j) :
    Function.Injective (restrictPair (S.edge i j h).toAddMonoidHom (secondSub f i) (secondSub f j)) := by
  intro x y hxy
  apply Subtype.ext
  apply (S.edge i j h).injective
  ext a
  obtain ⟨u,v,rfl⟩ := generated_cover f j a
  have hh := congrFun (congrArg DFunLike.coe hxy) v
  change S.edge i j h x.val v.val = S.edge i j h y.val v.val at hh
  have h₁ := generated_orthogonality S f cross j i (G.symm h) u x
  have h₂ := generated_orthogonality S f cross j i (G.symm h) u y
  rw [S.symmetric j i] at h₁ h₂
  simp only [AddChar.map_add_eq_mul,h₁,h₂,one_mul,hh]

/-- The first family of summands carries perfect restricted pairings. -/
noncomputable def firstSystem (cross : CrossOrthogonal S f) :
    System G (fun i => firstSub f i) := open Classical in
  { edge := fun i j h => AddEquiv.ofBijective _
      (perfect_of_two_injections _ _ (first_inj S f cross i j h)
        (first_inj S f cross j i (G.symm h)))
    symmetric := fun i j h a b => S.symmetric i j h a.val b.val }

/-- The second family of summands carries perfect restricted pairings. -/
noncomputable def secondSystem (cross : CrossOrthogonal S f) :
    System G (fun i => secondSub f i) := open Classical in
  { edge := fun i j h => AddEquiv.ofBijective _
      (perfect_of_two_injections _ _ (second_inj S f cross i j h)
        (second_inj S f cross j i (G.symm h)))
    symmetric := fun i j h a b => S.symmetric i j h a.val b.val }

omit [Fintype V] [DecidableEq V] in
@[simp] theorem firstSystem_eval (cross : CrossOrthogonal S f) (i j : V)
    (h : G.Adj i j) (a : firstSub f i) (b : firstSub f j) :
    (firstSystem S f cross).edge i j h a b = S.edge i j h a.val b.val := rfl

omit [Fintype V] [DecidableEq V] in
@[simp] theorem secondSystem_eval (cross : CrossOrthogonal S f) (i j : V)
    (h : G.Adj i j) (a : secondSub f i) (b : secondSub f j) :
    (secondSystem S f cross).edge i j h a b = S.edge i j h a.val b.val := rfl

omit [DecidableEq V] in
/-- Before translation, the graph coefficient factors exactly into the
two graph coefficients on the orthogonal summands. -/
theorem product_amplitude (cross : CrossOrthogonal S f)
    (u : ∀ i, firstSub f i) (v : ∀ i, secondSub f i) :
    (open Classical in S.amplitude (fun i => (u i).val + (v i).val) =
      (firstSystem S f cross).amplitude u * (secondSystem S f cross).amplitude v) := by
  classical
  unfold System.amplitude graphPhase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  induction p using Sym2.inductionOn with
  | _ i j =>
    simp only [pairTerm_mk]
    by_cases h : G.Adj i j
    · simp only [System.phases_edge _ h,firstSystem_eval,secondSystem_eval,map_add,
        AddChar.add_apply,AddChar.map_add_eq_mul,generated_orthogonality S f cross i j h]
      have hr := generated_orthogonality S f cross j i (G.symm h) (u j) (v i)
      rw [S.symmetric j i (G.symm h)] at hr
      simp [hr]
    · rw [S.phases.off_edge h,(firstSystem S f cross).phases.off_edge h,
        (secondSystem S f cross).phases.off_edge h,one_mul]

/-- Addition identifies the product of recovered subgroups with the
original vertex group. -/
noncomputable def sumEquiv (cross : CrossOrthogonal S f) (neighbor : ∀ i, ∃ j, G.Adj i j)
    (i : V) : (firstSub f i × secondSub f i) ≃+ A i :=
  AddEquiv.ofBijective
    ({ toFun := fun k => k.1.val+k.2.val
       map_zero' := zero_add _
       map_add' := fun a b => by
          change (a.1.val + b.1.val) + (a.2.val + b.2.val) =
            (a.1.val + a.2.val) + (b.1.val + b.2.val)
          ac_rfl } : (firstSub f i × secondSub f i) →+ A i)
    ⟨fun ⟨u,v⟩ ⟨u',v'⟩ he => by
      change u.val + v.val = u'.val + v'.val at he
      have h : u.val - u'.val = v'.val - v.val := by
        apply (sub_eq_sub_iff_add_eq_add).mpr
        simpa [add_comm] using he
      have hu := generated_disjoint S f cross neighbor i _ ((firstSub f i).sub_mem u.property u'.property)
        (show u.val-u'.val ∈ secondSub f i from by rw [h]; exact (secondSub f i).sub_mem v'.property v.property)
      have hu' : u = u' := Subtype.ext (sub_eq_zero.mp hu)
      subst u'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel he)),
      fun a => by
        obtain ⟨u,v,h⟩ := generated_cover f i a
        exact ⟨(u,v),h⟩⟩

/-- Recover independent label bijections for each of the two systems. -/
theorem label_equivalences (cross : CrossOrthogonal S f) (neighbor : ∀ i, ∃ j, G.Adj i j)
    (i : V) (x₀ : X i) (y₀ : Y i) :
    ∃ (u : X i ≃ firstSub f i) (v : Y i ≃ secondSub f i),
      ∀ x y, f i (x,y) = f i (x₀,y₀) + (u x).val + (v y).val := by
  let u (x : X i) : firstSub f i :=
    ⟨f i (x,y₀) - f i (x₀,y₀), AddSubgroup.subset_closure ⟨x,x₀,y₀,rfl⟩⟩
  let v (y : Y i) : secondSub f i :=
    ⟨f i (x₀,y) - f i (x₀,y₀), AddSubgroup.subset_closure ⟨x₀,y,y₀,rfl⟩⟩
  have h (x : X i) (y : Y i) : f i (x,y) = f i (x₀,y₀) + (u x).val + (v y).val := by
    have he := split_labels S f cross neighbor i x x₀ y y₀
    have := (sub_eq_iff_eq_add.mp he)
    change _ = f i (x₀,y₀) + (f i (x,y₀) - f i (x₀,y₀)) + (f i (x₀,y) - f i (x₀,y₀))
    exact this.trans (by ac_rfl)
  have hpair (a : X i × Y i) :
      sumEquiv S f cross neighbor i (u a.1,v a.2) = f i a - f i (x₀,y₀) := by
    change (f i (a.1,y₀) - f i (x₀,y₀)) + (f i (x₀,a.2) - f i (x₀,y₀)) =
      f i a - f i (x₀,y₀)
    exact (split_labels S f cross neighbor i a.1 x₀ a.2 y₀).symm
  have surj : Function.Surjective (fun a : X i × Y i => (u a.1,v a.2)) := by
    intro b
    obtain ⟨a,ha⟩ := (f i).surjective (sumEquiv S f cross neighbor i b + f i (x₀,y₀))
    refine ⟨a,(sumEquiv S f cross neighbor i).injective ?_⟩
    rw [hpair,ha,add_sub_cancel_right]
  have hu : Function.Bijective u := by
    constructor
    · intro x x' he
      have e := congrArg Subtype.val he
      have e' : f i (x,y₀) = f i (x',y₀) := by rw [h x y₀,h x' y₀,e]
      exact congrArg Prod.fst ((f i).injective e')
    · intro a
      obtain ⟨p,hp⟩ := surj (a,0)
      exact ⟨p.1,congrArg Prod.fst hp⟩
  have hv : Function.Bijective v := by
    constructor
    · intro y y' he
      have e := congrArg Subtype.val he
      have e' : f i (x₀,y) = f i (x₀,y') := by rw [h x₀ y,h x₀ y',e]
      exact congrArg Prod.snd ((f i).injective e')
    · intro a
      obtain ⟨p,hp⟩ := surj (0,a)
      exact ⟨p.2,congrArg Prod.snd hp⟩
  exact ⟨Equiv.ofBijective u hu,Equiv.ofBijective v hv,h⟩

end CatalyticCodes.GraphSplitSystems

#print axioms CatalyticCodes.GraphSplitSystems.product_amplitude

#print axioms CatalyticCodes.GraphSplitSystems.label_equivalences
