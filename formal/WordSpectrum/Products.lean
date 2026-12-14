import WordSpectrum.Templates

/-! Direct sums preserve the joint probes coordinatewise under multiplication. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {p d : ℕ} {ι S X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]

def join (f : (Fin d → X) → A) (g : (Fin d → Y) → A)
    (x : Fin d → X × Y) := f (fun i => (x i).1) + g (fun i => (x i).2)

lemma join_multi {f : (Fin d → X) → A} {g : (Fin d → Y) → A}
    (hf : Multi f) (hg : Multi g) : Multi (join f g) := by
  let l : ∀ _ : Fin d, X × Y →+ X := fun _ => AddMonoidHom.fst _ _
  let r : ∀ _ : Fin d, X × Y →+ Y := fun _ => AddMonoidHom.snd _ _
  change Multi (fun x => f (push l x) + g (push r x))
  intro i x y z
  simp only [push_input,map_add,hf i _ _ _,hg i _ _ _]
  abel

variable [Fintype ι] [NeZero p] [Fintype X] [Fintype Y]

omit [AddCommGroup X] [AddCommGroup Y] in
lemma probe_join (c : Template p d ι) (f : (Fin d → X) → ZMod p)
    (g : (Fin d → Y) → ZMod p) : probe c (join f g) = probe c f * probe c g := by
  let e : (Fin d → ι → X × Y) ≃ (Fin d → ι → X) × (Fin d → ι → Y) :=
    ⟨fun x => (fun i j => (x i j).1,fun i j => (x i j).2),
      fun w i j => (w.1 i j,w.2 i j),fun _ => rfl,fun _ => rfl⟩
  have he : law (test c (join f g)) = law (test c f) * law (test c g) := by
    rw [←law_product]
    apply law_equiv e
    intro x
    simp [test,join,mul_add,Finset.sum_add_distrib,pick,e]
    rfl
  exact (congrArg (fun m => ‖m ZMod.stdAddChar‖) he).trans (norm_mul _ _)

lemma readings_mul {c : S → Template p d ι} :
    ∀ r ∈ readings c, ∀ s ∈ readings c, r*s ∈ readings c := by
  rintro _ ⟨X,f,hf,rfl⟩ _ ⟨Y,g,hg,rfl⟩
  simpa only [probe_join,←Pi.mul_def] using realize c (join_multi hf hg)

lemma readings_one (c : S → Template p d ι) : 1 ∈ readings c := by
  let f : (Fin d → ZMod p) → ZMod p := fun _ => 0
  have h : Multi f := fun _ _ _ _ => (zero_add _).symm
  have h' : (fun i => probe (c i) f) = 1 := by
    funext i
    simp [probe,bias,mean,test,f]
  rw [←h']
  exact realize c h

end WordSpectrum
