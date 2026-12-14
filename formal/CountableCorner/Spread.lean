import CountableCorner.NormalForm

/-! Spread the two inverse presentation matrices to one neighbourhood. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion
variable {A : Type u} [AddCommGroup A] [Module R A] {m : Ideal R} {p : R}

lemma PPoint.control (P : PPoint m) (h : Axis m p)
    {K : Submodule R (Seq R)} (g : CG K) (L : Submodule R A) (B : Seq R →ₗ[R] A)
    (k : ∀ x ∈ K, ∃ s ∉ m, s • B x ∈ L) :
    ∃ v, Off m v ∧ ∀ e, v ∣ e → ∀ x ∈ K, e • B x ∈ L := by
  obtain ⟨v,u,t⟩ := P.uniform h (g.map B) L (by rintro _ ⟨x,hx,rfl⟩;exact k x hx)
  refine ⟨v,u,?_⟩
  rintro _ ⟨z,rfl⟩ x hx
  rw [mul_comm,mul_smul]
  exact smul_mem _ _ (t _ (mem_map_of_mem hx))

lemma spread (P : PPoint m) (h : Axis m p) (pA : CP R A) :
    ∃ (e : R) (V : Seq R →ₗ[R] A) (n : ℕ → ℕ), Off m e ∧
      (∀ x, e • V x = V x) ∧ (∀ y : A, ∃ x, V x = e • y) ∧
      ∀ x, V x = 0 ↔ e • x ∈ powers p n := by
  obtain ⟨π,D,C,n,s,k,g,w,u,v⟩ := germ_diagonal h pA
  obtain ⟨a,ha,h₁⟩ := P.control h (powers_cg p n) ⊥ (π.comp D)
    (fun x hx => by
      obtain ⟨r,a,b⟩ := g x hx
      refine ⟨r,a,?_⟩
      rw [Submodule.mem_bot,LinearMap.comp_apply]
      exact b)
  obtain ⟨b,hb,h₂⟩ := P.control h (seq_cg _) ⊥ (π.comp (D.comp C - LinearMap.id))
    (fun x _ => by
      obtain ⟨r,a,b⟩ := w x
      refine ⟨r,a,?_⟩
      rw [Submodule.mem_bot,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply]
      exact b)
  obtain ⟨c,hc,h₃⟩ := P.control h k (powers p n) C u
  obtain ⟨d,hd,h₄⟩ := P.control h (seq_cg _) (powers p n) (C.comp D - LinearMap.id)
    (fun x _ => by
      rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply]
      exact v x)
  let e := (a*b)*(c*d)
  have q : Off m e := Off.mul h.prime (Off.mul h.prime ha hb) (Off.mul h.prime hc hd)
  have a' : a ∣ e := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have b' : b ∣ e := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have c' : c ∣ e := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have d' : d ∣ e := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  let V := e • (π.comp D)
  have ve (x) : e • V x = V x := by rw [show V x = e • π (D x) from rfl,←mul_smul,q.2]
  refine ⟨e,V,n,q,ve,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := s y
    have z := h₂ e b' x trivial
    rw [Submodule.mem_bot,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply] at z
    rw [map_sub,smul_sub,sub_eq_zero] at z
    exact ⟨C x,z⟩
  intro x
  constructor
  · intro l
    have t : D (e • x) ∈ π.ker := by
      rw [LinearMap.mem_ker,map_smul,map_smul]
      exact l
    have r := h₃ e c' _ t
    rw [map_smul,map_smul,←mul_smul,q.2] at r
    have j := h₄ e d' x trivial
    rw [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.id_apply] at j
    rw [smul_sub] at j
    simpa only [sub_sub_cancel] using sub_mem r j
  intro l
  have z := h₁ e a' _ l
  rw [Submodule.mem_bot] at z
  change V (e • x) = 0 at z
  rwa [map_smul,ve] at z

end
end CountableCorner
