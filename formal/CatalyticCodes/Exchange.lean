import CatalyticCodes.Quaternion

/-!
The nine-register transformation. We separate the four shear steps and
the quaternionic rotation so the only phase correction is a character
on the last four registers.
-/

namespace CatalyticCodes

variable {A R : Type*} [AddCommGroup A] [AddCommGroup R]

def sum4 (q : A → R) (t : Four A) :=
  q t.1 + q t.2.1 + q t.2.2.1 + q t.2.2.2

variable (q : A → R) (B : A →+ A →+ R) (hq : ∀ x y, q (x + y) = q x + q y + B x y)

include hq in
theorem polar4 (x y : Four A) :
    sum4 q (x+y) = sum4 q x + sum4 q y + pair4 B x y := by
  simp only [sum4,pair4,Prod.fst_add,Prod.snd_add,hq]
  abel

include hq in
theorem correction (s : Coeff) (hs : s.Good A) :
    ∃ c : Four A →+ R, ∀ t, c t = sum4 q (s.rot t) + sum4 q t := by
  refine ⟨AddMonoidHom.mk' (fun t => sum4 q (s.rot t) + sum4 q t) ?_, fun _ => rfl⟩
  intro x y
  dsimp only
  rw [s.rot_add,polar4 q B hq,polar4 q B hq,anti s hs]
  abel

include hq in
theorem shear (w u v : A) :
    q (w+u) + q (w-v) - q (w+u-v) = q w + B u v := by
  simp only [sub_eq_add_neg,hq,map_add,map_neg,AddMonoidHom.add_apply]
  abel

abbrev Nine (A : Type*) := A × Four A × Four A

def pre (w : A) (u : Four A) : Four A :=
  (w, w+u.1, w+u.1+u.2.1, w+u.1+u.2.1+u.2.2.1)

def ladder (x : Nine A) : Nine A :=
  let (w,u,v) := x
  let b := pre w u - v
  (w+u.1+u.2.1+u.2.2.1+u.2.2.2, b, b+u)

theorem ladder_inj : Function.Injective (ladder : Nine A → Nine A) := by
  rintro ⟨w,u,v⟩ ⟨z,a,b⟩ h
  simp only [ladder, Prod.mk.injEq] at h
  obtain ⟨ha,hb,hc⟩ := h
  rw [hb] at hc
  obtain rfl := add_left_cancel hc
  simp only [add_left_inj] at ha
  subst z
  simp only [sub_right_inj] at hb
  rw [hb]

def change (s : Coeff) (x : Nine A) : Nine A :=
  let t := ladder x
  (t.1,t.2.1,s.rot t.2.2)

theorem change_bijective [Finite A] (s : Coeff) (hs : s.Good A) :
    Function.Bijective (change (A := A) s) := by
  suffices hi : Function.Injective (change (A := A) s) from ⟨hi, Finite.surjective_of_injective hi⟩
  intro x y h
  apply ladder_inj
  have ht : Function.Injective (s.rot (A := A)) := (s.perm hs).injective
  simp only [change,Prod.mk.injEq,ht.eq_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

def map4 {D : Type*} (f : A → D) (t : Four A) : Four D :=
  (f t.1,f t.2.1,f t.2.2.1,f t.2.2.2)

def map9 {D : Type*} (f : A → D) (t : Nine A) : Nine D :=
  (f t.1,map4 f t.2.1,map4 f t.2.2)

theorem change_natural {D : Type*} [AddCommGroup D] (f : A →+ D)
    (s : Coeff) (x : Nine A) : map9 f (change s x) = change s (map9 f x) := by
  change (f (ladder x).1, map4 f (ladder x).2.1,
    map4 f (s.rot (ladder x).2.2)) = _
  have hm : ∀ t, map4 f (s.rot t) = s.rot (map4 f t) := s.rot_natural f
  rw [hm]
  simp [map4,map9,change,ladder,pre]

include hq in
theorem ladder_phase (x : Nine A) :
    q (ladder x).1 + sum4 q (ladder x).2.1 - sum4 q (ladder x).2.2 =
      q x.1 + pair4 B x.2.1 x.2.2 := by
  rcases x with ⟨w,⟨a,b,c,d⟩,⟨i,j,k,l⟩⟩
  simp only [ladder,pre,sum4,pair4,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    sub_add_eq_add_sub]
  have H := shear q B hq
  have h1 := H w a i
  have h2 := H (w+a) b j
  have h3 := H (w+a+b) c k
  have h4 := H (w+a+b+c) d l
  have H' := congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) (congrArg₂ (· + ·) h3 h4)
  dsimp only at H'
  apply sub_eq_zero.mp
  rw [← sub_eq_zero.mpr H']
  abel

include hq in
theorem nine_phase (s : Coeff) (hs : s.Good A) :
    ∃ c : Four A →+ R, ∀ x : Nine A,
      q (change s x).1 + sum4 q (change s x).2.1 + sum4 q (change s x).2.2 =
      q x.1 + pair4 B x.2.1 x.2.2 + c (ladder x).2.2 := by
  obtain ⟨c,hc⟩ := correction q B hq s hs
  refine ⟨c, fun x => ?_⟩
  rw [hc,← ladder_phase q B hq x]
  simp only [change]
  abel

end CatalyticCodes
