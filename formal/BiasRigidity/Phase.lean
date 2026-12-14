import BiasRigidity.Recursion
import BiasRigidity.Descent

/-! An intrinsic phase is a character in each variable. We do not
fix its alphabet, image, or conductor. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

def IsPhase (f : (∀ i, X i) → ℂ) : Prop :=
  ∀ i x, f (input i x 0) = 1 ∧
    ∀ y z, f (input i x (y+z)) = f (input i x y) * f (input i x z)

variable [Fintype κ] [∀ i, Fintype (X i)]

lemma encode [Nonempty κ] {f : (∀ i, X i) → ℂ} (hf : IsPhase f) :
    ∃ (N : ℕ) (_ : NeZero N) (g : (∀ i, X i) → ZMod N),
      (∀ i, LinearAt (input i) g) ∧ ∀ x, ZMod.stdAddChar (g x) = f x := by
  let N := Fintype.card (∀ i, X i)
  haveI : NeZero N := ⟨Fintype.card_ne_zero⟩
  have hp : ∀ x, (f x)^N = 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty κ)
    intro x
    have he : input i x x = x := by funext;simp [input]
    have hn : ∀ n : ℕ, f (input i x (n • x)) = (f x)^n := by
      intro n
      induction n with
      | zero => rw [zero_smul,(hf i x).1,pow_zero]
      | succ n ih => rw [succ_nsmul,(hf i x).2,ih,he,pow_succ]
    rw [←hn,show N • x = 0 from card_nsmul_eq_zero,(hf i x).1]
  choose g hg using fun x => from_root (hp x)
  refine ⟨N,inferInstance,g,?_,hg⟩
  intro i x y z
  apply ZMod.injective_stdAddChar
  rw [hg,AddChar.map_add_eq_mul,hg,hg,(hf i x).2]

/-- Fixing the exact positive value, not merely a positive lower bound,
bounds every essential input size. -/
theorem phase_width (hk : 2 ≤ Fintype.card κ) {a : ℝ} (ha : 0 < a) :
    ∃ B : ℕ, ∀ (Y : κ → Type) [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
      (f : (∀ i, Y i) → ℂ), IsPhase f → ‖𝔼 x, f x‖ = a → ∀ i, width f i ≤ B := by
  haveI : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  let C := conductor (Fintype.card κ) a
  haveI : NeZero C := ⟨(conductor_pos _ _).ne'⟩
  obtain ⟨B,hB⟩ := free_bound a C hk
  refine ⟨B,?_⟩
  intro Y _ _ f hf hb i
  obtain ⟨q,hq,g,hg,he⟩ := encode hf
  have h : bias ZMod.stdAddChar g = a := by simpa only [bias,mean,he] using hb
  obtain ⟨n,v,hv,ha',hw⟩ := reduce_phase ha (N:=C) rfl hg ZMod.stdAddChar h
  have e : f = fun x => ZMod.stdAddChar (g x) := funext fun x => (he x).symm
  rw [e,hw]
  exact hB n v (fun j => hv.1 j (Finset.mem_univ _)) ha' i

#print axioms phase_width

end
end BiasRigidity
