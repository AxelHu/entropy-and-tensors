import QuotientBaer.Bounded

/-! The quotient Baer test is equivalent, in dimension zero, to the
corner splitting test with two inputs on two generators. It already
controls every finite arity for finite generators and the same relation
bound. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


open PiTensorProduct
variable {X A : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup A] [Module R A]
    {f : X →ₗ[R] A} {ι : Type} [Finite ι] {W : Type*} [AddCommGroup W] [Module R W]

lemma mixed [Module.Finite R A] (l : AllSI R ℵ₀) (sf : Function.Surjective f)
    (pA : CP R A) {T : Multi R ι X W} (ht : Layer (fun _ => f) T) :
    T ∈ Slices W (fun _ => f) := by
  classical
  let K := (Slices W (fun _ : ι => f)).comap (LinearMap.toSpanSingleton R _ T)
  have z : K = ⊤ := by
    by_contra n
    obtain ⟨m,hm,v⟩ := Ideal.exists_le_maximal K n
    obtain ⟨d,q,j,p,r⟩ := (topological R).mp l
    by_cases a : FieldAt m
    · obtain ⟨e,u,h⟩ := shrink d hm p (fun _ v => v.1)
      have reg : RegularOn e := by
        apply regular_off e u.2
        intro y hy ey
        by_contra t
        exact ey (h y ⟨hy,t,hy.isPrime.one_notMem⟩ (fun i => t (i.symm ▸ a)))
      obtain ⟨b⟩ := reg.atlas j pA sf
      have a : Layer (fun _ => e • f) (e • T) := by
        intro r x g
        rw [MultilinearMap.smul_apply,←mul_smul]
        apply ht
        intro i
        rw [mul_smul];exact g i
      exact u.1 (v (slices_le (f := fun _ => f) (fun _ x h => by
        rw [LinearMap.smul_apply,h,smul_zero]) (atlas_slices b a)))
    obtain ⟨w,z⟩ := r m hm a
    have hm' : Exceptional m := ⟨hm.isPrime,d,w,(Stalk.chain d hm.isPrime
      (q _ hm)).profile z⟩
    letI := Fintype.ofFinite ι
    obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := R) (M := A)
    obtain ⟨t,nt,g⟩ := hm'.eliminate pA sf ht _ S hS rfl
    exact nt (v g)
  have t : (1:R) • T ∈ Slices W (fun _ => f) := (show (1:R) ∈ K by rw [z];trivial)
  rwa [one_smul] at t

variable {Y B : ι → Type u} [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
  [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)] (g : ∀ i, Y i →ₗ[R] B i)

theorem countable_split [∀ i, Module.Finite R (B i)] (l : AllSI R ℵ₀)
    (s : ∀ i, Function.Surjective (g i)) (p : ∀ i, CP R (B i)) : SplitLayers g := by
  let T := lift.symm (gates g).mkQ
  have e : lift T = (gates g).mkQ := LinearEquiv.apply_symm_apply _ _
  have t : Layer g T := (layer_kernel g).mpr (by rw [e,ker_mkQ])
  obtain ⟨d,hd⟩ := slices_factor g (diagonal g
    (mixed l (onto g s) (cp_pi p) (common_layer g t)))
  exact ⟨d,hd.trans e⟩



def CompactlyPresented (R A : Type u) [CommRing R] [AddCommGroup A] [Module R A]
    (κ : Cardinal.{u}) : Prop :=
  ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module R X) (_ : Module.Free R X)
    (_ : Module.Finite R X) (f : X →ₗ[R] A), Function.Surjective f ∧ Size f.ker κ

theorem bounded_split [∀ i, Module.Finite R (B i)]
    (k : ℵ₀ ≤ κ) (l : AllSI R κ) (s : ∀ i, Function.Surjective (g i))
    (c : ∀ i, CompactlyPresented R (B i) κ) :
    SplitLayers g := by
  rcases le_or_gt κ ℵ₀ with a|a
  · have h : AllSI R ℵ₀ := le_antisymm a k ▸ l
    apply countable_split g h s
    intro i
    obtain ⟨X,_,_,_,_,f,sf,q⟩ := c i
    exact present (cg_size size_top) f sf (cg_size (lower q a))
  have u : AllSI R ℵ₁ := (criterion R _).mpr (((criterion R _).mp l).mono
    (aleph0_lt_iff_aleph_one_le.mp a))
  exact generated_split (profile_full fun k => (criterion R _).mp ((full R).mp u k)) g s

def Diagonal (R : Type u) [CommRing R] (κ : Cardinal.{u}) : Prop :=
  ∀ U : Submodule R (R × R), Size U κ → SplitImage (Profile.p U)

theorem detect (k : ℵ₀ ≤ κ) :
    AllSI R κ ↔ RegularPowers R ∧ Diagonal R κ := by
  constructor
  · intro l
    refine ⟨((planes R k).mp l).1,fun U v => split_image _ ?_⟩
    apply bounded_split _ k l (fun _ => U.mkQ_surjective)
    intro i
    exact ⟨R × R,inferInstance,inferInstance,inferInstance,inferInstance,
      U.mkQ,U.mkQ_surjective,by rw [ker_mkQ];exact v⟩
  exact fun v => (planes R k).mpr ⟨v.1,fun U h => good (v.2 U h)⟩

#print axioms countable_split
#print axioms bounded_split
#print axioms detect
end
end QuotientBaer
