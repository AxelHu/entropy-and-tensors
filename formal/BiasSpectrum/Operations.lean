import BiasSpectrum.Upper

/-! Direct sums, output homomorphisms and reindexing of arguments. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

variable {B ι : Type} [AddCommGroup B] [DecidableEq ι] [Fintype ι]

lemma law_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y)
    (f : X → A) (g : Y → A) (h : ∀ x, f x = g (e x)) : law f = law g := by
  funext χ
  exact Fintype.expect_equiv e _ _ (fun x => congrArg χ (h x))

lemma genuine_mul {μ ν : Law A} (hμ : μ ∈ genuine κ A) (hν : ν ∈ genuine κ A) :
    μ*ν ∈ genuine κ A := by
  obtain ⟨X,f,hf,rfl⟩ := hμ
  obtain ⟨Y,g,hg,rfl⟩ := hν
  let Z := fun i => (X i).obj × (Y i).obj
  let l : ∀ i, Z i →+ (X i).obj := fun _ => AddMonoidHom.fst _ _
  let r : ∀ i, Z i →+ (Y i).obj := fun _ => AddMonoidHom.snd _ _
  let F := fun x => f (push l x) + g (push r x)
  have h : ∀ i, LinearAt (input i) F := by
    intro i x y z
    simp only [F,push_input,map_add,hf i _ _ _,hg i _ _ _]
    abel
  let e : (∀ i, Z i) ≃ (∀ i, (X i).obj) × (∀ i, (Y i).obj) :=
    ⟨fun x => (push l x,push r x),fun y i => (y.1 i,y.2 i),fun _ => rfl,fun _ => rfl⟩
  rw [← law_product, ←law_equiv e F _ (fun _ => rfl)]
  exact mem_genuine h

lemma laws_mul {μ ν : Law A} (hμ : μ ∈ laws κ A) (hν : ν ∈ laws κ A) :
    μ*ν ∈ laws κ A := by
  have hm : MapsTo (fun p : Law A × Law A => p.1*p.2) (genuine κ A ×ˢ genuine κ A) (genuine κ A) :=
    fun _ hp => genuine_mul hp.1 hp.2
  have h := hm.closure continuous_mul
  rw [closure_prod_eq] at h
  exact @h (μ,ν) ⟨hμ,hν⟩

lemma laws_one : (1 : Law A) ∈ laws κ A := by
  let f : (κ → ZMod 1) → A := fun _ => 0
  have he : law f = 1 := by funext χ;simp [law,mean,f]
  rw [← he]
  exact subset_closure (mem_genuine (f:=f) (fun _ _ _ _ => (zero_add _).symm))

def forward (π : A →+ B) (μ : Law A) : Law B := fun χ => μ (χ.compAddMonoidHom π)

lemma continuous_forward (π : A →+ B) : Continuous (forward π) :=
  continuous_pi fun _ => continuous_apply _

lemma genuine_forward (π : A →+ B) : MapsTo (forward π) (genuine κ A) (genuine κ B) := by
  rintro _ ⟨X,f,hf,rfl⟩
  exact mem_genuine (f:=fun x => π (f x)) (fun i x y z => by simp only [hf i x y z,map_add])

lemma laws_forward (π : A →+ B) : MapsTo (forward π) (laws κ A) (laws κ B) :=
  (genuine_forward π).closure (continuous_forward π)

lemma genuine_reindex (e : ι ≃ κ) : genuine κ A ⊆ genuine ι A := by
  rintro _ ⟨X,f,hf,rfl⟩
  let P := fun i => (X i).obj
  let u := Equiv.piCongrLeft P e
  have hu : ∀ x y, u (x+y) = u x + u y := by
    intro x y
    funext k
    obtain ⟨i,rfl⟩ := e.surjective k
    simp [u,Equiv.piCongrLeft_apply_apply]
  have hm : ∀ i x y, u (input i x y) = input (e i) (u x) (u y) := by
    intro i x y
    funext k
    obtain ⟨j,rfl⟩ := e.surjective k
    simp [u,Equiv.piCongrLeft_apply_apply,input]
  rw [← law_equiv u (fun x => f (u x)) f (fun _ => rfl)]
  exact mem_genuine (f:=fun x => f (u x))
    (fun i x y z => by simp only [hm,hu,hf (e i) _ _ _])

lemma laws_reindex (e : ι ≃ κ) : laws κ A = laws ι A :=
  congrArg closure (Subset.antisymm (genuine_reindex e) (genuine_reindex e.symm))

#print axioms laws_mul
#print axioms laws_reindex

end
end BiasSpectrum
