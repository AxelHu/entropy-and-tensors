import LocalDecoder.Arithmetic
import Mathlib.Algebra.Field.ZMod

/-! Even the automorphisms acting identically on the observed quotient
obstruct equivariant refinement. -/
namespace LocalDecoder
open Finset
noncomputable section
namespace Shear

variable {p m : ℕ} [Fact p.Prime]
abbrev X (p m : ℕ) := Cyc p 2 × (Fin m → ZMod p)
abbrev B (p m : ℕ) := X p m →ₗ[ℤ] X p m →ₗ[ℤ] Cyc p 2

def modp (p : ℕ) := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
def obs (p m : ℕ) : X p m →ₗ[ℤ] ZMod p :=
  (modp p).toAddMonoidHom.toIntLinearMap.comp (LinearMap.fst ℤ _ _)

def U (p m : ℕ) := LinearMap.ker (obs p m)

def marker (p : ℕ) : ZMod p →+ Cyc p 2 :=
  ZMod.lift p ⟨{toFun := fun z => (z : Cyc p 2)*p,
                 map_zero' := by simp,
                 map_add' := by intro x y;simp [add_mul]},by
    change ((p:ℤ):Cyc p 2)*p=0
    rw [Int.cast_natCast,←sq,←Nat.cast_pow]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl⟩

lemma marker_cast (p : ℕ) (z : ℤ) : marker p (z : ZMod p) = (z : Cyc p 2)*p :=
  by unfold marker;rw [ZMod.lift_coe];rfl

lemma marker_one (p : ℕ) : marker p 1 = p := by
  simpa using marker_cast p 1

lemma mk (p : ℕ) [NeZero p] (x : ZMod p) : modp p (marker p x) = 0 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [marker_cast,map_mul,map_natCast,ZMod.natCast_self,mul_zero]

omit [Fact p.Prime] in
lemma unmk (a : Cyc p 2) (h : modp p a = 0) : ∃ z, marker p z = a := by
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  obtain ⟨b,rfl⟩ := h
  exact ⟨(b : ZMod p),by rw [marker_cast,Int.cast_mul,Int.cast_natCast,mul_comm]⟩

def shift (p m : ℕ) (i : Fin m) (c : ZMod p) : X p m ≃ₗ[ℤ] X p m where
  toFun x := (x.1 + marker p (c*x.2 i), x.2)
  invFun y := (y.1 - marker p (c*y.2 i), y.2)
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by simp [mul_add,add_add_add_comm]
  map_smul' z x := by
    change (z • x.1 + marker p (c*(z • x.2 i)), z • x.2) = (z • (x.1 + marker p (c*x.2 i)), z • x.2)
    rw [mul_smul_comm,map_zsmul,smul_add]

def Invariant (K : Submodule ℤ (X p m)) : Prop :=
  ∀ f : X p m ≃ₗ[ℤ] X p m, (∀ x, obs p m (f x) = obs p m x) → ∀ x ∈ K, f x ∈ K

lemma mark (K : Submodule ℤ (X p m)) (ku : K ≤ U p m) (hk : Invariant K) (h : K ≠ ⊥) :
    ((p : Cyc p 2), (0 : Fin m → ZMod p)) ∈ K := by
  obtain ⟨⟨a,z⟩,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  by_cases hz : z = 0
  · subst z
    obtain ⟨b,rfl⟩ := unmk a (ku hx)
    have hb : b ≠ 0 := by intro he;apply hn;simp [he]
    obtain ⟨s,hs⟩ := ZMod.intCast_surjective b⁻¹
    have hs' := K.smul_mem s hx
    have e : s • marker p b = (p : Cyc p 2) := by
      rw [←map_zsmul,zsmul_eq_mul,hs,inv_mul_cancel₀ hb,marker_one]
    simpa only [Prod.smul_mk,smul_zero,e] using hs'
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by by_contra! h; exact hz (funext h)
  have e : ∀ x : X p m, obs p m (shift p m i (z i)⁻¹ x) = obs p m x := by
    intro x
    change modp p (x.1+_) = modp p x.1
    rw [map_add,mk,add_zero]
  have a' := K.sub_mem (hk _ e _ hx) hx
  change (a+marker p ((z i)⁻¹*z i),z)-(a,z) ∈ K at a'
  simpa [inv_mul_cancel₀ hi,marker_one] using a'

def first (p m : ℕ) : B p m :=
  let f := LinearMap.fst ℤ (Cyc p 2) (Fin m → ZMod p)
  (LinearMap.mul ℤ (Cyc p 2)).compl₁₂ f f

omit [Fact p.Prime] in
lemma obs_index (p m : ℕ) : Nat.card (X p m ⧸ U p m) = p := by
  have sur : Function.Surjective (obs p m) := by
    intro y
    obtain ⟨x,h⟩ := ZMod.castHom_surjective (dvd_pow_self p (by decide : 2 ≠ 0)) y
    exact ⟨(x,0),h⟩
  exact (Nat.card_congr (LinearMap.quotKerEquivOfSurjective _ sur).toEquiv).trans
    (Nat.card_zmod _)

omit [Fact p.Prime] in
lemma first_zero (x : X p m) (hx : x ∈ U p m) (y : X p m) (hy : y ∈ U p m) :
    first p m x y = 0 := by
  obtain ⟨a,ha⟩ := unmk x.1 hx
  obtain ⟨b,hb⟩ := unmk y.1 hy
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨d,rfl⟩ := ZMod.intCast_surjective b
  change x.1*y.1 = 0
  rw [←ha,←hb,marker_cast,marker_cast,mul_mul_mul_comm,←sq,←Nat.cast_pow,
    show ((↑(p^2:ℕ)) : Cyc p 2)=0 from ZMod.natCast_self _,mul_zero]

theorem dichotomy (K L : Submodule ℤ (X p m)) (ku : K ≤ U p m) (lu : L ≤ U p m)
    (hk : Invariant K) (hl : Invariant L)
    (f g : B p m) (e : first p m = f + g)
    (hf : ∀ x ∈ K, ∀ y, f x y = 0) (hg : ∀ x, ∀ y ∈ L, g x y = 0) :
    K = ⊥ ∨ L = ⊥ := by
  by_contra! h
  let x : X p m := (1,0)
  have hx : p • x = ((p : Cyc p 2), (0 : Fin m → ZMod p)) := by simp [x]
  have u := hf _ (hx.symm ▸ mark K ku hk h.1 : p • x ∈ K) x
  have v := hg x _ (hx.symm ▸ mark L lu hl h.2 : p • x ∈ L)
  rw [map_nsmul,LinearMap.smul_apply] at u
  rw [map_nsmul] at v
  have z : p • first p m x x = 0 := by
    rw [e,LinearMap.add_apply,LinearMap.add_apply,smul_add,u,v,add_zero]
  change p • ((1:Cyc p 2)*1) = 0 at z
  rw [mul_one,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at z
  exact (Nat.not_dvd_of_pos_of_lt (Fact.out : p.Prime).pos
    (by have := (Fact.out : p.Prime).one_lt; nlinarith)) z

omit [Fact p.Prime] in
lemma whole (p m : ℕ) : Nat.card (X p m) = p^(m+2) := by
  rw [Nat.card_prod,Nat.card_fun,Nat.card_zmod,Nat.card_zmod,Nat.card_eq_fintype_card,
    Fintype.card_fin,pow_add,mul_comm]

#print axioms dichotomy

end Shear
end
end LocalDecoder
