import MatchTPP.Coordinates

/-! A product fibre in any class-two group is a matching family.
    A quotient fibre costs an extra block for the residual central product. -/
noncomputable section
namespace MatchTPP
open QuadraticTPP Subgroup DigitTPP
open scoped commutatorElement
variable {G I J K L : Type*} [Group G] (s : Layer G)

def score (x a y b : G) := s.c x a⁻¹ * s.c (x*y) b⁻¹

lemma shuffle (x a y b z c : G) (w : s.W) (p : G) (e : x*y*z = w.val*p) :
    x*a⁻¹ * (y*b⁻¹) * (z*c⁻¹) =
    (score s x a y b * w).val * (a⁻¹*b⁻¹*p*c⁻¹) := by
  have h : x*a⁻¹ * (y*b⁻¹) * (z*c⁻¹) =
      (s.c x a⁻¹).val * (a⁻¹ * ((x*y)*b⁻¹) * z * c⁻¹) := by
    rw [s.shuffle x a⁻¹]
    simp only [mul_assoc]
  rw [h,s.shuffle (x*y) b⁻¹,← mul_assoc a⁻¹,(s.center (s.c (x*y) b⁻¹) a⁻¹).symm.eq]
  simp only [score,coe_mul,mul_assoc]
  rw [← mul_assoc y z,← mul_assoc x (y*z),← mul_assoc x y,e]
  rw [mul_assoc w.val,← mul_assoc b⁻¹ w.val,(s.center w b⁻¹).symm.eq]
  simp only [mul_assoc]
  rw [← mul_assoc a⁻¹ w.val,(s.center w a⁻¹).symm.eq]
  simp only [mul_assoc]

variable {x : I → G} {y : J → G} {z : K → G} (h : UniqueTriple x y z)
include h in
theorem fibre [Finite G] (d : L ↪ I × J × K) (p : G)
    (w : L → s.W) (prod : ∀ i, x (d i).1 * y (d i).2.1 * z (d i).2.2 = (w i).val * p)
    {A : Type*} [Fintype A] (m : L → A → ℕ) (l : A → Additive s.W)
    (coord : ∀ i, dotN A (Additive s.W) (m i) l = Additive.ofMul (w i)) :
    ∃ (S : Finset (G ⧸ center G)) (r : L → ((S ⊕ S) ⊕ A) → ℕ)
      (c : L → ((S ⊕ S) ⊕ A) → Additive s.W),
      Fintype.card S = Group.rank (G ⧸ center G) ∧ Matching (dotN _ _) r c := by
  obtain ⟨S,u,v,hs,hc⟩ := coordinates s
  let a := fun i => x (d i).1
  let b := fun i => y (d i).2.1
  let f := fun i => z (d i).2.2
  let r : L → ((S ⊕ S) ⊕ A) → ℕ := fun i =>
    Sum.elim (Sum.elim (u (a i)) (u (a i*b i))) (m i)
  let c : L → ((S ⊕ S) ⊕ A) → Additive s.W := fun j =>
    Sum.elim (Sum.elim (v (a j)⁻¹) (v (b j)⁻¹)) l
  refine ⟨S,r,c,hs,fun i j => ⟨fun eq => ?_,by rintro rfl; rfl⟩⟩
  have hr (i j) : dotN _ _ (r i) (c j) =
      Additive.ofMul (score s (a i) (a j) (b i) (b j) * w i) := by
    rw [eval,Fintype.sum_sum_type,Fintype.sum_sum_type]
    change dotN S _ (u (a i)) (v (a j)⁻¹) + dotN S _ (u (a i*b i)) (v (b j)⁻¹) +
      dotN A _ (m i) l = _
    rw [hc,hc,coord]; rfl
  rw [hr,hr] at eq
  have eh := Additive.ofMul.injective eq
  have hf : a i * (a j)⁻¹ * (b i * (b j)⁻¹) * (f i * (f j)⁻¹) = 1 := by
    rw [shuffle s _ _ _ _ _ _ _ _ (prod i),eh,← shuffle s _ _ _ _ _ _ _ _ (prod j)]
    simp [a,b,f]
  obtain ⟨h₁,h₂,h₃⟩ := h _ _ _ _ _ _ hf
  exact d.injective (Prod.ext h₁ (Prod.ext h₂ h₃))

end MatchTPP
