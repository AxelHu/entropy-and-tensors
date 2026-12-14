import LocalDecoder.Code

/-! A bilinear witness. At a selected edge, split each integral
observation into a high part and a highly divisible part. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

variable {C D : Code ι}

structure Cut (C D : Code ι) (a : ℕ) where
  I : Finset ι
  deep : ∀ i ∈ I, a ≤ C.N i + C.A i
  low : ∀ i ∉ I, a ≤ C.A i + D.B
  enough : C.B ≤ a

namespace Cut
variable (p : ℕ) (u : Cut C D a) (v : Cut D C a)

def topPart : (ι → ℤ) →ₗ[ℤ] ℤ := raw p C.A u.I

def rest : (ι → ℤ) →ₗ[ℤ] ℤ := raw p C.A univ - topPart p u

lemma multiple (x : ι → ℤ) : dv p (a-D.B) (rest p u x) := by
  classical
  rw [rest,LinearMap.sub_apply,raw_split p C.A u.I]
  change dv _ _ (_ + _ - raw p C.A u.I x)
  rw [add_sub_cancel_left]
  exact raw_small (fun i hi => by have := u.low i (mem_compl.mp hi); omega) _

omit [Fintype ι] in
lemma kill_top {x : ι → ℤ} (h : project p C.N x = 0) :
    dv p a (topPart p u x) := raw_killed u.deep h

lemma kill_rest {x : ι → ℤ} (h : project p C.N x = 0) :
    dv p C.B (rest p u x) :=
  (raw_killed (fun i _ => C.period i) h).sub ((kill_top p u h).weaken u.enough)

def value (x y : ι → ℤ) : ℤ :=
  topPart p u x * topPart p v y - rest p u x * rest p v y

lemma subtract_x (x x' y : ι → ℤ) :
    value p u v (x-x') y = value p u v x y - value p u v x' y := by
  unfold value;rw [map_sub,map_sub];ring

lemma subtract_y (x y y' : ι → ℤ) :
    value p u v x (y-y') = value p u v x y - value p u v x y' := by
  unfold value;rw [map_sub,map_sub];ring

lemma vanish_x {x : ι → ℤ} (h : project p C.N x = 0) (y : ι → ℤ) :
    dv p a (value p u v x y) :=
  (((kill_top p u h).mul (dv.base _ (topPart p v y))).weaken (by omega)).sub
    (((kill_rest p u h).mul (multiple p v y)).weaken (by omega))

lemma vanish_y {y : ι → ℤ} (h : project p D.N y = 0) (x : ι → ℤ) :
    dv p a (value p u v x y) :=
  (((dv.base _ (topPart p u x)).mul (kill_top p v h)).weaken (by omega)).sub
    (((multiple p u x).mul (kill_rest p v h)).weaken (by omega))

variable [NeZero p]

def form (x : group p C.N) (y : group p D.N) : Cyc p a :=
  (value p u v (chooseRep x) (chooseRep y) : Cyc p a)

@[simp] lemma form_eq (x y : ι → ℤ) :
    form p u v (project p C.N x) (project p D.N y) = (value p u v x y : Cyc p a) := by
  let X := chooseRep (project p C.N x)
  let Y := chooseRep (project p D.N y)
  have hx : project p C.N (X-x) = 0 := by rw [map_sub,choose_proj,sub_self]
  have hy : project p D.N (Y-y) = 0 := by rw [map_sub,choose_proj,sub_self]
  have e := (dv.cast _).mpr (vanish_x p u v hx Y)
  have f := (dv.cast _).mpr (vanish_y p u v hy x)
  rw [subtract_x,Int.cast_sub,sub_eq_zero] at e
  rw [subtract_y,Int.cast_sub,sub_eq_zero] at f
  exact e.trans f

def witness : group p C.N →ₗ[ℤ] group p D.N →ₗ[ℤ] Cyc p a :=
  LinearMap.mk₂ ℤ (form p u v)
    (by
      intro x x' y
      obtain ⟨x,rfl⟩ := proj_onto _ _ x
      obtain ⟨x',rfl⟩ := proj_onto _ _ x'
      obtain ⟨y,rfl⟩ := proj_onto _ _ y
      rw [←map_add,form_eq,form_eq,form_eq];simp [value];ring)
    (by
      intro c x y
      obtain ⟨x,rfl⟩ := proj_onto _ _ x
      obtain ⟨y,rfl⟩ := proj_onto _ _ y
      rw [←map_smul,form_eq,form_eq];simp only [value,map_smul];simp [zsmul_eq_mul];ring)
    (by
      intro x y y'
      obtain ⟨x,rfl⟩ := proj_onto _ _ x
      obtain ⟨y,rfl⟩ := proj_onto _ _ y
      obtain ⟨y',rfl⟩ := proj_onto _ _ y'
      rw [←map_add,form_eq,form_eq,form_eq];simp [value];ring)
    (by
      intro c x y
      obtain ⟨x,rfl⟩ := proj_onto _ _ x
      obtain ⟨y,rfl⟩ := proj_onto _ _ y
      rw [←map_smul,form_eq,form_eq];simp only [value,map_smul];simp [zsmul_eq_mul];ring)

omit [NeZero p] in
lemma identity (x y : ι → ℤ) :
    value p u v x y =
      raw p C.A univ x * raw p D.A univ y -
        rest p u x * raw p D.A univ y - raw p C.A univ x * rest p v y := by
  unfold value rest; simp only [LinearMap.sub_apply]; ring

lemma box (ha : a ≤ C.B + D.B) {x : group p C.N} {y : group p D.N} (h : x ∈ Code.U p C) (k : y ∈ Code.U p D) :
    witness p u v x y = 0 := by
  obtain ⟨x,rfl⟩ := proj_onto _ _ x
  obtain ⟨y,rfl⟩ := proj_onto _ _ y
  rw [Code.member] at h k
  change form p u v _ _ = 0
  rw [form_eq,dv.cast,identity]
  have e : dv p (a-D.B) (raw p C.A univ x) := h.weaken (by omega)
  exact (((e.mul k).weaken (by omega)).sub (((multiple p u x).mul k).weaken
    (by omega))).sub ((h.mul (multiple p v y)).weaken (by omega))

end Cut

end
end LocalDecoder
