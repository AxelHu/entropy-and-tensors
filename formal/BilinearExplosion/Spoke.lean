import BilinearMoments.Alternator
import FactorialThreshold.Compression

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


abbrev Bi (K V : Type) [Field K] [AddCommGroup V] [Module K V] :=
  V →ₗ[K] V →ₗ[K] K

abbrev ZeroDiag (B : Bi K V) := ∀ x, B x x = 0

abbrev rk (B : Bi K V) := finrank K (LinearMap.range B)

variable {B C : Bi K V} {p : Dual K V} {x : V}

lemma skew (h : ZeroDiag B) (x y : V) : B x y = - B y x := by
  have he := h (x+y)
  rw [map_add B,LinearMap.add_apply,map_add,map_add,h x,h y,zero_add,add_zero] at he
  exact eq_neg_of_add_eq_zero_left he

def pull (f : X →ₗ[K] V) : Bi K V →ₗ[K] Bi K X where
  toFun B := B.compl₁₂ f f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pull_eval (f : X →ₗ[K] V) (y z : X) :
    pull f B y z = B (f y) (f z) := rfl

def spoke (A : Submodule K (Bi K V)) (p : Dual K V) :=
  A ⊓ LinearMap.ker (pull (LinearMap.ker p).subtype)

variable {A : Submodule K (Bi K V)} (hA : ∀ C ∈ A, ZeroDiag C)

lemma spoke_eval (hx : p x = 1) (ha : ZeroDiag C) (hc : C ∈ spoke A p) (u v : V) :
    C u v = p u * C x v - p v * C x u := by
  let u' : LinearMap.ker p :=
    ⟨u - (p u) • x,by rw [LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]⟩
  let v' : LinearMap.ker p :=
    ⟨v - (p v) • x,by rw [LinearMap.mem_ker,map_sub,map_smul,hx,smul_eq_mul,mul_one,sub_self]⟩
  have he := congrArg (fun T : Bi K (LinearMap.ker p) => T u' v') hc.2
  change C (u - (p u) • x) (v - (p v) • x) = 0 at he
  rw [map_sub C,map_smul C,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_sub,
      map_smul,map_smul,ha x,skew ha u x,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  linear_combination he

def test (x : V) : Bi K V →ₗ[K] Dual K V where
  toFun C := C x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hA in
lemma spoke_inj (hx : p x = 1) : Disjoint (spoke A p) (LinearMap.ker (test x)) := by
  rw [Submodule.disjoint_def]
  intro C hC h
  change C x = 0 at h
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  rw [spoke_eval hx (hA C hC.1) hC,h]
  simp

variable [FiniteDimensional K V]
lemma hyperdim (hx : p x = 1) :
    finrank K (LinearMap.ker p) + 1 = finrank K V := by
  have hp : p ≠ 0 := by rintro rfl; simp at hx
  have h := p.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_iff_ne_zero.mpr hp),
    finrank_top,finrank_self] at h
  omega

include hA in
lemma spoke_bound (hx : p x = 1) :
    finrank K (spoke A p) + 1 ≤ finrank K V := by
  have h : (spoke A p).map (test x) ≤ LinearMap.ker (Dual.eval K V x) := by
    rintro _ ⟨C,hC,rfl⟩
    exact hA C hC.1 x
  have he := Submodule.finrank_mono h
  have hh' := FactorialThreshold.image_cost (K := K) (V := Bi K V) (W := Dual K V) (test x) (spoke A p)
  rw [(spoke_inj hA hx).eq_bot,finrank_bot,add_zero] at hh'
  rw [hh'] at he
  have hh := hyperdim (p := Dual.eval K V x) (x := p) hx
  rw [Subspace.dual_finrank_eq] at hh
  omega


end BilinearExplosion
end
