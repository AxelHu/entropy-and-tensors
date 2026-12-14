import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Algebra.Order.BigOperators.Expect

/-! A coordinate resampling involution. Conditioning in one position
is expressed by averaging a character of the entire resampled block. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section
open scoped BigOperators Classical


variable {U V A B : Type*} [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup A] [AddCommGroup B]

def Switch (m : U → U → U) : Prop := ∀ x y, m (m x y) (m y x) = x

def LinearAt (m : U → U → U) (F : U → A) : Prop :=
  ∀ x y z, F (m x (y+z)) = F (m x y) + F (m x z)

def packHom {U A : Type*} [AddCommGroup U] [AddCommGroup A] (F : U → A)
    (h : ∀ y z, F (y+z) = F y + F z) : U →+ A where
  toFun := F
  map_add' := h
  map_zero' := by
    have he := h 0 0
    rw [zero_add] at he
    exact (add_left_cancel (show F 0 + F 0 = F 0 + 0 by rw [add_zero,←he]))

def fiber {m : U → U → U} {F : U → A} (h : LinearAt m F) (χ : AddChar A ℂ) (x : U) :
    AddChar U ℂ := χ.compAddMonoidHom (packHom (fun y => F (m x y)) (h x))

@[simp] lemma fiber_apply {m : U → U → U} {F : U → A} (h : LinearAt m F)
    (χ : AddChar A ℂ) (x y : U) : fiber h χ x y = χ (F (m x y)) := rfl

omit [AddCommGroup U] [AddCommGroup V] in
lemma prod_mean [Fintype U] [Fintype V] (f : U × V → ℂ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  rw [← Finset.expect_product, Finset.univ_product_univ]

lemma resample [Fintype U] {m : U → U → U} (hm : Switch m) (f : U → ℂ) :
    (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (m x y) := by
  let r : U × U → U × U := fun p => (m p.1 p.2,m p.2 p.1)
  have hr : Function.Involutive r := fun ⟨x,y⟩ => Prod.ext (hm _ _) (hm _ _)
  have he := Fintype.expect_bijective r hr.bijective
    (fun p : U × U => f (m p.1 p.2)) (fun p : U × U => f p.1) (fun _ => rfl)
  rw [prod_mean,prod_mean] at he
  simpa only [Fintype.expect_const] using he.symm

variable [Fintype U] {m : U → U → U} {F G : U → A}

def mean (χ : AddChar A ℂ) (F : U → A) := 𝔼 x, χ (F x)
def bias (χ : AddChar A ℂ) (F : U → A) := ‖mean χ F‖

lemma mean_fiber (hm : Switch m) (h : LinearAt m F) (χ : AddChar A ℂ) :
    mean χ F = 𝔼 x, if fiber h χ x = 0 then (1:ℂ) else 0 := by
  rw [mean,resample hm]
  exact Finset.expect_congr rfl fun x _ => AddChar.expect_eq_ite (fiber h χ x)

lemma mean_eq_bias (hm : Switch m) (h : LinearAt m F) (χ : AddChar A ℂ) :
    mean χ F = (bias χ F : ℂ) := by
  rw [bias,mean_fiber hm h, Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast,Complex.ofReal_div,Complex.ofReal_natCast]

lemma bias_rational (hm : Switch m) (h : LinearAt m F) (χ : AddChar A ℂ) :
    ∃ q : ℚ, (q:ℝ) = bias χ F := by
  rw [bias,mean_fiber hm h, Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast]
  exact ⟨(↑(Finset.univ.filter fun x => fiber h χ x = 0).card:ℚ)/Fintype.card U,by simp⟩

lemma bias_compare (hm : Switch m) (h : LinearAt m F) (g : LinearAt m G)
    (χ : AddChar A ℂ) (he : ∀ x, fiber g χ x = 0 → fiber h χ x = 0) :
    bias χ G ≤ bias χ F := by
  rw [bias,bias,mean_fiber hm h,mean_fiber hm g,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he x (Finset.mem_filter.mp hx).2⟩

lemma bias_drop (hm : Switch m) (h : LinearAt m F) (χ : AddChar A ℂ)
    (g : U → ℂ) (hg : ∀ x y, g (m x y) = g x) (hu : ∀ x, ‖g x‖ = 1) :
    ‖𝔼 x, χ (F x) * g x‖ ≤ bias χ F := by
  rw [resample hm]
  simp_rw [hg,← Finset.expect_mul]
  have hf : ∀ x, (𝔼 y, χ (F (m x y))) = if fiber h χ x = 0 then (1:ℂ) else 0 :=
    fun x => AddChar.expect_eq_ite (fiber h χ x)
  simp_rw [hf]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  rw [bias,mean_fiber hm h]
  simp only [norm_mul,hu,mul_one,apply_ite (fun z : ℂ => ‖z‖),norm_one,norm_zero]
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,norm_div,
    Complex.norm_natCast,le_refl]

end
end BiasSpectrum
