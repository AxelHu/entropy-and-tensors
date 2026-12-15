import AdditiveGrowth.Experiments

/-! An abstract logarithmic growth bound from a family of finite tests. -/

noncomputable section
namespace AdditiveGrowth
open Finset
open scoped Classical Pointwise

variable {X Y Z I : Type*}

def Detects (L : Finset I) (B : Finset Y) (g : I → X × Y → Z)
    (N : ℕ) (A : Finset X) : Prop :=
  ∃ C F : Finset X, C.Nonempty ∧ C ⊂ A ∧ F ⊆ A ∧ #A ≤ N * #C ∧ #A ≤ 2 * #F ∧
    ∀ x ∈ F, ∀ y ∈ B, ∃ i ∈ L, ∀ c ∈ C, ∀ b ∈ B, g i (c,b) ≠ g i (x,y)

def weight (N : ℕ) : ℝ := 1 / (2 * N : ℝ)

lemma split_fee {a c f b m : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 < b)
    (hm : 0 < m) (h₁ : a ≤ m*c) (h₂ : a ≤ 2*f) :
    1 / (2*m) * b * a ≤ c / a * (f * b) := by
  calc
    _ = (a/m) / a * (a/2 * b) := by field_simp
    _ ≤ _ := by
      have h : a / m ≤ c := (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact h₁)
      have ha' : a / 2 ≤ f := by linarith
      have hf : 0 < f := by linarith
      gcongr

lemma detect_gain {L : Finset I} {B : Finset Y} {g : I → X × Y → Z}
    {N : ℕ} {A : Finset X} (hb : B.Nonempty) (hn : 0 < N)
    (hd : Detects L B g N A) :
    ∃ C : Finset X, C.Nonempty ∧ C ⊂ A ∧
      package L C B g + package L (A \ C) B g + weight N * #B * #A ≤
        package L A B g := by
  obtain ⟨C,F,hc,hc',hf,h1,h2,he⟩ := hd
  refine ⟨C,hc,hc',le_trans (add_le_add le_rfl ?_)
      (package_split hb hc hc' hf he)⟩
  exact split_fee (by exact_mod_cast card_pos.mpr (hc.mono hc'.1))
    (by exact_mod_cast card_pos.mpr hc) (by exact_mod_cast card_pos.mpr hb)
    (by exact_mod_cast hn) (by exact_mod_cast h1) (by exact_mod_cast h2)

lemma singleton_base {L : Finset I} {B : Finset Y} {g : I → X × Y → Z}
    (hg : ∀ i ∈ L, ∀ x, Function.Injective (fun b : Y => g i (x,b))) (x : X) :
    package L {x} B g = (#L:ℝ) * #B * Real.log #B := by
  have he (i : I) (hi : i ∈ L) (y : Y) (hy : y ∈ B) :
      count ({x} ×ˢ B) (g i) (g i (x,y)) = 1 := by
    have heq : fibre ({x} ×ˢ B) (g i) (g i (x,y)) = {(x,y)} := by
      ext ⟨a,b⟩
      simp only [fibre,mem_filter,mem_product,mem_singleton,Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl,_⟩,h⟩
        exact ⟨rfl,hg i hi _ h⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨rfl,hy⟩,rfl⟩
    rw [count,heq,card_singleton,Nat.cast_one]
  calc
    _ = ∑ _ ∈ L, ∑ _ ∈ B, Real.log #B := by
      refine sum_congr rfl fun i hi => ?_
      rw [score,sum_product,sum_singleton]
      refine sum_congr rfl fun y hy => ?_
      rw [cost,he i hi y hy,div_one,card_product,card_singleton,one_mul]
    _ = _ := by simp [mul_assoc]

end AdditiveGrowth
