import LocalDecoder.Witness

/-! Passing every zero-rectangle test forces at least one endpoint of
an edge to pay for its prescribed height. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

variable {C D : Code ι} [NeZero p]

abbrev Input (p : ℕ) (C : Code ι) := group p C.N
abbrev Label (p : ℕ) (C : Code ι) := Submodule ℤ (Input p C)
abbrev Bimap (p : ℕ) (C D : Code ι) (a : ℕ) :=
  Input p C →ₗ[ℤ] Input p D →ₗ[ℤ] Cyc p a

def Serves {p : ℕ} [NeZero p] {C D : Code ι} {a : ℕ}
    (T : Bimap p C D a) (K : Label p C) (L : Label p D) : Prop :=
  ∃ f g : Bimap p C D a, T = f + g ∧ (∀ x ∈ K, ∀ y, f x y = 0) ∧
    (∀ x, ∀ y ∈ L, g x y = 0)

def Charge (p : ℕ) (C : Code ι) (K : Label p C) (t c : ℕ) : Prop :=
  ∀ x : ι → ℤ, p^t • project p C.N x ∈ K → dv p c (raw p C.A univ x)

variable {K : Label p C} {L : Label p D}

omit [Fintype ι] in
lemma routed_zero (T : Bimap p C D a) (r : Serves T K L)
    {x : Input p C} {y : Input p D} (hx : p^t • x ∈ K) (hy : p^t • y ∈ L) :
    p^t • T x y = 0 := by
  obtain ⟨f,g,rfl,hf,hg⟩ := r
  have s := hf _ hx y
  have v := hg x _ hy
  rw [map_nsmul,LinearMap.smul_apply] at s
  rw [map_nsmul] at v
  rw [LinearMap.add_apply,LinearMap.add_apply,smul_add,s,v,add_zero]

lemma member_power {x : ι → ℤ} (h : p^t • project p C.N x ∈ Code.U p C) :
    dv p C.B ((p:ℤ)^t * raw p C.A univ x) := by
  rw [←map_nsmul,Code.member,map_nsmul,nsmul_eq_mul,Nat.cast_pow] at h
  exact h

lemma product_zero (u : Cut C D a) (v : Cut D C a)
    (r : Serves (Cut.witness p u v) K L) (hK : K ≤ Code.U p C)
    (hL : L ≤ Code.U p D) (x y : ι → ℤ)
    (hx : p^t • project p C.N x ∈ K) (hy : p^t • project p D.N y ∈ L) :
    dv p a ((p:ℤ)^t * (raw p C.A univ x * raw p D.A univ y)) := by
  have z := routed_zero (Cut.witness p u v) r hx hy
  change p^t • Cut.form p u v _ _ = 0 at z
  rw [Cut.form_eq,nsmul_eq_mul,Nat.cast_pow,←Int.cast_natCast,←Int.cast_pow,←Int.cast_mul,
    dv.cast,Cut.identity,mul_sub,mul_sub] at z
  have f := ((member_power (hK hx)).mul (Cut.multiple p v y)).weaken (ha:=show a ≤ C.B+(a-C.B) by omega)
  have g := ((Cut.multiple p u x).mul (member_power (hL hy))).weaken (ha:=show a ≤ a-D.B+D.B by omega)
  rw [mul_assoc] at f
  rw [mul_left_comm] at g
  have s := (z.add f).add g
  rw [sub_add_cancel,sub_add_cancel] at s
  exact s

lemma edge (hp : p.Prime) (u : Cut C D a) (v : Cut D C a)
    (r : Serves (Cut.witness p u v) K L) (hK : K ≤ Code.U p C) (hL : L ≤ Code.U p D)
    (he : a = t+c+d) :
    Charge p C K t c ∨ Charge p D L t d := by
  by_contra! h
  unfold Charge at h
  push Not at h
  obtain ⟨⟨x,hx,fx⟩,⟨y,hy,fy⟩⟩ := h
  have z := product_zero u v r hK hL x y hx hy
  cases c with
  | zero => exact fx (dv.base _ _)
  | succ c =>
    cases d with
    | zero => exact fy (dv.base _ _)
    | succ d => exact nondvd_mul hp fx fy (z.drop hp (by omega))

end
end LocalDecoder
