import BiasSpectrum.Operations

/-! Adjoining a scalar variable realizes the affine map
x ↦ 1/p + (1−1/p)x on the one-parameter family of prime-field laws. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Prime
variable (p : ℕ) [Fact p.Prime]

def line (x : ℝ) : Law (ZMod p) :=
  fun χ => if χ = 0 then 1 else (x:ℂ)

lemma line_continuous : Continuous (line p) := by
  apply continuous_pi
  intro χ
  by_cases h : χ = 0
  · simp only [line,h,if_true];exact continuous_const
  · simp only [line,h,if_false];exact Complex.continuous_ofReal

lemma line_injective : Function.Injective (line p) := by
  have hn : (ZMod.stdAddChar (N:=p)) ≠ 0 := by
    intro h
    exact one_ne_zero (ZMod.injective_stdAddChar (N:=p)
      ((DFunLike.congr_fun h 1).trans (DFunLike.congr_fun h 0).symm))
  intro x y e
  simpa [line,hn] using congrFun e ZMod.stdAddChar

def times (z : ZMod p) : ZMod p →+ ZMod p := packHom (fun v => z*v) (mul_add z)

def suspend (μ : Law (ZMod p)) : Law (ZMod p) :=
  fun χ => 𝔼 z, μ (χ.compAddMonoidHom (times p z))

lemma suspend_continuous : Continuous (suspend p) := by
  apply continuous_pi
  intro χ
  unfold suspend
  simp only [Fintype.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finset_sum
  intro z _
  exact continuous_apply _

lemma suspend_genuine : MapsTo (suspend p) (genuine κ (ZMod p)) (genuine (Option κ) (ZMod p)) := by
  rintro _ ⟨X,f,hf,rfl⟩
  let W : Option κ → Alphabet
    | none => {obj := ZMod p}
    | some i => X i
  let Y : Option κ → Type := fun i => (W i).obj
  letI : ∀ i : Option κ, AddCommGroup (Y i) := fun i => (W i).group
  letI : ∀ i : Option κ, Fintype (Y i) := fun i => (W i).finite
  let tail : (∀ i, Y i) → (∀ i, (X i).obj) := fun x : ∀ i, Y i => fun j => x (some j)
  let g : (∀ i, Y i) → ZMod p := fun x => (x none : ZMod p) * f (tail x)
  have h : ∀ i : Option κ, LinearAt (U:=∀ i, Y i) (A:=ZMod p) (input (X:=Y) i) g := by
    intro i x y z
    cases i with
    | none =>
      have hh : ∀ u, tail (input none x u) = tail x := by intro u;funext j;simp [tail,input]
      simp only [g,hh,input,if_true,Pi.add_apply];exact add_mul _ _ _
    | some i =>
      have hh : ∀ u, tail (input (some i) x u) = input i (tail x) (tail u) := by
        intro u;funext j;simp [tail,input]
      have h₁ : ∀ u, input (some i) x u none = x none := fun _ => rfl
      have ha : tail (y+z) = tail y + tail z := rfl
      simp only [g,hh,h₁,ha,hf i _ _ _,mul_add]
  have he : law g = suspend p (law f) := by
    let e := Equiv.piOptionEquivProd (β:=Y)
    let v := fun x : ZMod p × (∀ i, (X i).obj) => x.1 * f x.2
    rw [law_equiv e g v (fun _ => rfl)]
    funext χ
    exact prod_mean (fun x => χ (v x))
  rw [←he]
  exact mem_genuine (f:=g) h

lemma suspend_laws : MapsTo (suspend p) (laws κ (ZMod p)) (laws (Option κ) (ZMod p)) :=
  (suspend_genuine p).closure (suspend_continuous p)

lemma suspend_line (x : ℝ) :
    suspend p (line p x) = line p ((p:ℝ)⁻¹+(1-(p:ℝ)⁻¹)*x) := by
  funext χ
  by_cases h : χ = 0
  · subst χ
    have he : ∀ z, (0 : AddChar (ZMod p) ℂ).compAddMonoidHom (times p z) = 0 :=
      fun z => by ext; rfl
    simp [suspend,line,he]
  have ht : ∀ z, χ.compAddMonoidHom (times p z) = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro e
      by_contra hz
      apply h
      ext u
      have he : χ (z*(u/z)) = 1 := DFunLike.congr_fun e (u/z)
      rw [mul_div_cancel₀ u hz] at he
      exact he
    · rintro rfl
      ext u;change χ (0*u) = 1
      simp
  have he : ∀ z, line p x (χ.compAddMonoidHom (times p z)) =
      (if z = 0 then 1-(x:ℂ) else 0) + (x:ℂ) := by
    intro z
    by_cases hz : z = 0 <;> simp [line,ht,hz]
  unfold suspend
  simp only [he,Finset.expect_add_distrib,Fintype.expect_const]
  simp only [line,if_neg h]
  rw [Fintype.expect_eq_sum_div_card]
  simp [ZMod.card,div_eq_mul_inv]
  ring

#print axioms suspend_line
#print axioms suspend_laws
end Prime

end
end BiasSpectrum
