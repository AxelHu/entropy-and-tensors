import LayerPacking.Families
import LayerPacking.Long

/-! Two simultaneous pencils do not justify replacing the second actual
input by a long representative. The extra short--short cut closes that gap. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


lemma cross_cancel (T : Tri X Y Z W) {x : X} {y y₀ : Y} {z z₀ : Z} {n : ℕ}
    (h₁ : n • T x y₀ z = 0) (h₂ : n • T x y z₀ = 0) (h₃ : n • T x y₀ z₀ = 0)
    (h₄ : T (n • x) (y-y₀) (z-z₀) = 0) : n • T x y z = 0 := by
  simpa only [map_nsmul,LinearMap.smul_apply,map_sub,LinearMap.sub_apply,smul_sub,h₁,h₂,h₃,
    sub_zero] using h₄

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

lemma band (hp : p.Prime) (hX : Primary p X)
    {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
    (hz : BoxZero T U V L) {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B)
    {m : ℕ} (hm : 0 < m) {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) :
    Cover p T (fun t => 4*m ≤ t ∧ t < 8*m ∧ t < B)
      ((8*(h:ℝ)+5)*B + 16*(B:ℝ)^2/m) := by
  have cu := cod_nonneg (p:=p) U
  have cv := cod_nonneg (p:=p) V
  have cl := cod_nonneg (p:=p) L
  let J := Finset.Ico (4*m) B
  have hh₁ : (J.card:ℝ) * B < (2:ℝ)^h := by
    have he : J.card ≤ B := by unfold J;rw [Nat.card_Ico];omega
    apply lt_of_le_of_lt _ hh
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) (by positivity)
  have hj : ∀ t ∈ J, 2*m ≤ t := fun _ ht => le_trans (by omega) (Finset.mem_Ico.mp ht).1
  have h₁ : BoxZero T.flip V U L := fun y hy x hx z h₀ => hz _ hx _ hy _ h₀
  have h₂ : BoxZero (rotate T) L U V := fun z h₀ x hx y hy => hz _ hx _ hy _ h₀
  obtain ⟨A,C,hAC,eAC⟩ := family_cover hp hX h₁ (b:=B) (by linarith) J hj hh₁
  obtain ⟨D,E,hDE,eDE⟩ := family_cover hp hX h₂ (b:=B) (by linarith) J hj hh₁
  obtain ⟨P,hP,eP⟩ := short_short hp hz m
  obtain ⟨Q,hQ,eQ⟩ := long_pair hp hz hm (B:=B) (by linarith) (by linarith)
  refine ⟨(A ⊓ D) ⊓ (P ⊓ Q),E ⊓ V,C ⊓ L,?_,?_⟩
  · linarith [cod_inf (p:=p) (A ⊓ D) (P ⊓ Q),cod_inf (p:=p) A D,cod_inf (p:=p) P Q,
      cod_inf (p:=p) E V,cod_inf (p:=p) C L]
  · intro t ht x hx y hy z h₀
    obtain ⟨ht₁,ht₂,ht₃⟩ := ht
    have htJ : t ∈ J := Finset.mem_Ico.mpr ⟨ht₁,ht₃⟩
    have hy' : y ∈ depth p (8*m) V := depth_incr V ht₂.le ((mem_depth.mp hy).2)
    have hz' : z ∈ depth p (8*m) L := depth_incr L ht₂.le ((mem_depth.mp h₀).2)
    obtain ⟨y₀,hY,z₀,hZ,e⟩ := eQ _ hy' _ hz'
    rw [mem_depth] at hx hy h₀
    exact cross_cancel T (n:=p^t) (x:=x) (y:=y) (z:=z) (y₀:=y₀) (z₀:=z₀)
      (eAC _ htJ _ hx.1.1 _ h₀.1 _ hY)
      (eDE _ htJ _ hx.1.2 _ hy.1 _ hZ)
      (eP _ ht₁ _ hx.2.1 _ hY _ hZ)
      (e _ hx.2.2)

#print axioms band

end
end LayerPacking
