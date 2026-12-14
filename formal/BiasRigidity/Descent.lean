import BiasRigidity.Width
import BiasSpectrum.Conductor

/-! Surjective changes of coordinates preserve the number of slices.
The common conductor selects one cyclic target, pointwise rather
than merely in distribution. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable {Y : κ → Type} [∀ i, AddCommGroup (Y i)]

lemma width_pull (d : ∀ i, X i →+ Y i) (hd : ∀ i, Function.Surjective (d i))
    (f : (∀ i, Y i) → ℂ) (i : κ) :
    width (fun x => f (push d x)) i = width f i := by
  let l := fun g : (∀ i, Y i) → ℂ => g ∘ push d
  have e : slices (fun x => f (push d x)) i = l ∘ (slices f i ∘ push d) := by
    funext y x;simp [slices,l,push_input]
  rw [width,e,Set.range_comp,(push_surjective hd).range_comp]
  exact Nat.card_image_of_injective (push_surjective hd).injective_comp_right _

variable [Fintype κ] [Nonempty κ] {q N : ℕ} [NeZero q] [NeZero N] {n : κ → ℕ}

open Free
lemma cyclic_pointwise (hd : N ∣ q) {f : Data q n → A} (hf : Atom (full κ) f)
    (χ : AddChar A ℂ) (hn : ∀ x, χ (N • f x) = 1) :
    ∃ g : Data N n → ZMod N, Atom (full κ) g ∧
      ∀ x, ZMod.stdAddChar (g (push (reduce hd n) x)) = χ (f x) := by
  choose h hh using fun x => from_root (N:=N)
    (show χ (f x) ^ N = 1 by rw [←χ.map_nsmul_eq_pow,hn])
  have hm : Atom (full κ) h := by
    apply full_atom
    intro i x y z
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,hh,hh,hh,hf.1 i (Finset.mem_univ _) x y z,χ.map_add_eq_mul]
  obtain ⟨g,hg,he⟩ := hm.factor (reduce_surjective hd n) (fun _ _ hx =>
    same_value_general hd (t:=(full κ).val) (u:=h) (ZModModule.char_nsmul_eq_zero N) hm hx)
  exact ⟨g,hg,fun x => (congrArg ZMod.stdAddChar (he x)).trans (hh x)⟩

variable [∀ i, Fintype (X i)]

theorem reduce_phase [Fintype A] {a : ℝ} (ha : 0 < a) (hN : conductor (Fintype.card κ) a = N)
    {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f) (χ : AddChar A ℂ)
    (hb : bias χ f = a) :
    ∃ (n : κ → ℕ) (g : Data N n → ZMod N), Atom (full κ) g ∧
      bias ZMod.stdAddChar g = a ∧
      ∀ i, width (fun x => χ (f x)) i = width (fun x => ZMod.stdAddChar (g x)) i := by
  let n := fun i => Fintype.card (X i)
  let q := N * ∏ i, n i
  haveI : NeZero q := ⟨mul_ne_zero (NeZero.ne N)
    (Finset.prod_ne_zero_iff.mpr fun i _ => Fintype.card_ne_zero)⟩
  have ha' : ∀ i, ∀ z : X i, q • z = 0 := by
    intro i z
    have hd : Fintype.card (X i) ∣ q :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) N
    obtain ⟨k,hk⟩ := hd
    rw [hk,mul_comm,mul_smul,card_nsmul_eq_zero,smul_zero]
  let d : ∀ i, Source q n i →+ X i := fun i => cover (ha' i)
  have hs : ∀ i, Function.Surjective (d i) := fun i => cover_surjective (ha' i)
  have hq : N ∣ q := dvd_mul_right _ _
  have hf' := (full_atom hf).pull d
  have he : bias χ (fun x => f (push d x)) = a :=
    (congrArg (fun ν : Law A => ‖ν χ‖) (law_pullback _ (push_surjective hs) f)).trans hb
  have hn := conductor_bound χ hf' ha he.ge
    (show (full κ).val.card = Fintype.card κ from Finset.card_univ)
  rw [hN] at hn
  obtain ⟨g,hg,he'⟩ := cyclic_pointwise hq hf' χ hn
  refine ⟨n,g,hg,?_,?_⟩
  · have he₁ := law_pullback _ (push_surjective (reduce_surjective hq n)) g
    rw [← he]
    change ‖law g ZMod.stdAddChar‖ = _
    rw [← he₁]
    simp only [law,bias,mean,he']
  · intro i
    rw [←width_pull d hs,←width_pull _ (reduce_surjective hq n)
      (fun x => ZMod.stdAddChar (g x))]
    simp only [he']

#print axioms reduce_phase

end
end BiasRigidity
