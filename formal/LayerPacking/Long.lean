import LayerPacking.Characters
import LayerPacking.Boxes

/-! The two long coordinates are lifted independently of the depth. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
  {T : Tri X Y Z W}

lemma scaled_zero (hz : BoxZero T U V L) {y : Y} {z : Z} {x : X}
    (hx : x ∈ U) {a b : ℕ} (hy : y ∈ depth p a V) (hl : z ∈ depth p b L) :
    p^(a+b) • T x y z = 0 := by
  have h := hz x hx _ (mem_depth.mp hy) _ (mem_depth.mp hl)
  rw [add_comm]
  simpa only [map_nsmul,LinearMap.smul_apply,pow_add,mul_smul] using h

lemma short_short [Finite X] (hp : p.Prime) (hz : BoxZero T U V L) (m : ℕ) :
    ∃ K : Submodule ℤ X, cod p K ≤ 3 * cod p U ∧
      ∀ t, 4*m ≤ t → ∀ x ∈ depth p t K,
      ∀ y ∈ depth p m V, ∀ z ∈ depth p m L, p^t • T x y z = 0 := by
  obtain ⟨K,h,e⟩ := cross_available hp U m
  refine ⟨K,h,?_⟩
  intro t ht x hx y hy z hl
  obtain ⟨u,hu,he⟩ := e t ht x hx
  calc
    p^t • T x y z = T (p^t • x) y z := by simp
    _ = T (p^(2*m) • u) y z := by rw [he]
    _ = 0 := by simpa [two_mul] using scaled_zero hz hu hy hl

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

omit [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W] in
lemma long_budget {m a b : ℕ} {B : ℝ} (hm : 0 < m)
    (ha : ((m:ℝ)+1)*a ≤ B) (hb : ((m:ℝ)+1)*b ≤ B) :
    ((16*m:ℕ):ℝ) * a * b ≤ 16*B^2/m := by
  have ha' : (m:ℝ)*a ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hb' : (m:ℝ)*b ≤ B := by linarith [Nat.cast_nonneg (α:=ℝ) b]
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith [mul_le_mul ha' hb' (by positivity) ((by positivity : (0:ℝ) ≤ m*a).trans ha')]

lemma long_pair (hp : p.Prime) (hz : BoxZero T U V L) {m : ℕ} (hm : 0 < m) {B : ℝ}
    (hv : cod p V ≤ B) (hl : cod p L ≤ B) :
    ∃ K : Submodule ℤ X, cod p K ≤ cod p U + 16*B^2/m ∧
      ∀ y ∈ depth p (8*m) V, ∀ z ∈ depth p (8*m) L,
      ∃ y₀ ∈ depth p m V, ∃ z₀ ∈ depth p m L, ∀ a ∈ K, T a (y-y₀) (z-z₀) = 0 := by
  obtain ⟨S,hS,hY,cY⟩ := generate_window hp V (by omega : m ≤ 8*m)
  obtain ⟨R,hR,hZ,cZ⟩ := generate_window hp L (by omega : m ≤ 8*m)
  have h : ∀ x ∈ U, ∀ y ∈ S, ∀ z ∈ R, p^(16*m) • T x y z = 0 := by
    intro x hx y hy z h₀
    rw [show 16*m = 8*m+8*m by omega]
    exact scaled_zero hz hx (hS hy) (hR h₀)
  obtain ⟨K,c,e⟩ := pairs_cut hp U T S R h
  refine ⟨K,c.trans (add_le_add le_rfl (long_budget hm (cY.trans hv) (cZ.trans hl))),?_⟩
  intro y hy z h₀
  obtain ⟨y₀,hy₀,v,hv',rfl⟩ := Submodule.mem_sup.mp (hY hy)
  obtain ⟨z₀,hz₀,w,hw',rfl⟩ := Submodule.mem_sup.mp (hZ h₀)
  refine ⟨y₀,hy₀,z₀,hz₀,fun a ha => ?_⟩
  simpa using e _ ha _ hv' _ hw'

end
end LayerPacking
