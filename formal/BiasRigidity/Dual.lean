import BiasRigidity.Radical
import BiasSpectrum.Moments

/-! One extra input, the dual of the output group, turns a
vector-valued zero probability into the bias of a phase. -/
namespace BiasRigidity
open Set Filter Topology BiasSpectrum
open scoped BigOperators Classical
noncomputable section

variable {κ : Type} [DecidableEq κ] {A : Type} [AddCommGroup A]
  {X : κ → Type} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type} [∀ s, AddCommGroup (H s)]
  {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

variable [Fintype A] [∀ i, Fintype (X i)]

def extSlot (X : κ → Type) [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    (A : Type) [AddCommGroup A] [Fintype A] : Option κ → Alphabet
  | none => {obj := AddChar A ℂ}
  | some i => {obj := X i}

abbrev Aug (X : κ → Type) [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    (A : Type) [AddCommGroup A] [Fintype A] (i : Option κ) :=
  (extSlot X A i).obj

def part (x : ∀ i, Aug X A i) : ∀ i, X i := fun i => x (some i)

def join (χ : AddChar A ℂ) (x : ∀ i, X i) : ∀ i, Aug X A i
  | none => χ
  | some i => x i

def probe (x : ∀ i, Aug X A i) : AddChar A ℂ := x none

def dual (f : (∀ i, X i) → A) (x : ∀ i, Aug X A i) :=
  probe x (f (part x))

variable {f : (∀ i, X i) → A}

lemma dual_phase (hf : ∀ i, LinearAt (input i) f) : IsPhase (dual f) := by
  intro i x
  cases i with
  | none =>
    have h : ∀ y, part (input none x y) = part x := by
      intro y;funext j;rfl
    unfold dual
    simp only [h]
    exact ⟨AddChar.zero_apply _,fun y z => AddChar.add_apply _ _ _⟩
  | some i =>
    have h : ∀ y, part (input (some i) x y) = input i (part x) (part y) := by
      intro y;funext j;by_cases hij : i=j <;> simp [part,input,hij]
    have h₀ : ∀ y, probe (input (some i) x y) = probe x := fun _ => rfl
    have h₁ : f (input i (part x) 0) = 0 :=
      map_zero (packHom (fun y => f (input i (part x) y)) (hf i (part x)))
    have hz : part (0 : ∀ j, Aug X A j) = 0 := rfl
    have hadd : ∀ y z : ∀ j, Aug X A j, part (y+z) = part y + part z := fun _ _ => rfl
    unfold dual
    simp only [h,h₀,hz,h₁,hadd,hf i _ _ _,AddChar.map_zero_eq_one,AddChar.map_add_eq_mul]
    simp

variable [Fintype κ]

theorem dual_mean (f : (∀ i, X i) → A) :
    (𝔼 y, dual f y) = 𝔼 x, if f x = 0 then (1:ℂ) else 0 := by
  let e := Equiv.piOptionEquivProd (β:=Aug X A)
  let g := fun x : AddChar A ℂ × (∀ i, X i) => x.1 (f x.2)
  rw [Fintype.expect_equiv e (dual f) g (fun _ => rfl),prod_mean]
  exact zero_fourier f

theorem dual_bias (f : (∀ i, X i) → A) :
    ‖𝔼 y, dual f y‖ = 𝔼 x, if f x = 0 then (1:ℝ) else 0 := by
  rw [dual_mean,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast]

end
end BiasRigidity
