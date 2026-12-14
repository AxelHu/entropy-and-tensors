import BiasSpectrum.PrimeTower

/-! A derivative argument using arbitrary positive linear observations of joint biases. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

variable {ι : Type} [Fintype ι] {C : Set (ι → ℝ)}
  {x : ι → ℝ} {a : Rank}

def score (w y : ι → ℝ) : ℝ := ∑ i, w i * y i

def reads (C : Set (ι → ℝ)) (w : ι → ℝ) := closure (score w '' C)

def Deep (C : Set (ι → ℝ)) (x : ι → ℝ) (a : Rank) : Prop :=
  ∀ w : ι → ℝ, (∀ i, 0 < w i) → score w x ∈ stage (reads C w) a

lemma deep_zero (hx : x ∈ C) : Deep C x 0 := by
  intro w _
  rw [stage_zero]
  exact subset_closure (mem_image_of_mem _ hx)

lemma score_mul (w x y : ι → ℝ) :
    score (w*x) y = score w (x*y) := by
  simp [score,mul_assoc]

lemma deep_mul {b : Rank} {y : ι → ℝ}
    (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C)
    (hp : ∀ r ∈ C, ∀ i, 0 < r i)
    (hx : Deep C x a) (hx' : ∀ i, 0 < x i) (hy : Deep C y b) :
    Deep C (x*y) (a+b) := by
  intro w hw
  have hs : reads C (w*x) ⊆ stage (reads C w) a := by
    apply closure_minimal _ (stage_closed isClosed_closure _)
    rintro _ ⟨r,hr,rfl⟩
    have hj : reads C (w*r) ⊆ reads C w := by
      apply closure_mono
      rintro _ ⟨s,hS,rfl⟩
      exact ⟨r*s,hm _ hr _ hS,(score_mul w r s).symm⟩
    rw [score_mul,mul_comm x,←score_mul]
    exact stage_mono hj _ (hx _ fun i => mul_pos (hw i) (hp _ hr i))
  rw [←score_mul]
  exact stage_shift continuous_id Function.injective_id (f:=id) hs b
    (hy _ fun i => mul_pos (hw i) (hx' i))

lemma deep_power (hm : ∀ r ∈ C, ∀ s ∈ C, r*s ∈ C)
    (hp : ∀ r ∈ C, ∀ i, 0 < r i) (h₁ : 1 ∈ C)
    (hx : Deep C x a) (hx' : ∀ i, 0 < x i) (n : ℕ) :
    Deep C (x^n) (a*n) := by
  induction n with
  | zero => simpa using deep_zero h₁
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,mul_add_one]
    exact deep_mul hm hp ih (fun i => by rw [Pi.pow_apply]; exact pow_pos (hx' i) _) hx

end WordSpectrum
