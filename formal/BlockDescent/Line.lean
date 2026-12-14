import BlockDescent.Operator

/-! A block on an anti-diagonal reads one slice, padded by zero outside the square. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {I J : Type*} [Fintype I] {B L D : ℕ}

def line (L t : ℕ) (w : J → I → H) (j : Fin L × J) (i : Fin L × I) : H :=
  if j.1.val + i.1.val + 1 = t then w j.2 i.2 else 0

def window (x : Fin L × I → A) (a : ℕ) : I → A :=
  if h : a < L then fun i => x (⟨a,h⟩,i) else 0

lemma scan (F : Probe H A C) (w : J → I → H) (x : Fin L × I → A)
    (r : Fin L) (j : J) (t : ℕ) (hr : r.val < t) :
    ∑ i, F (line L t w (r,j) i) (x i) = act F w (window x (t-1-r.val)) j := by
  rw [Fintype.sum_prod_type]
  by_cases lt : t-1-r.val < L
  · rw [sum_eq_single (⟨t-1-r.val,lt⟩ : Fin L)]
    · simp [line,window,lt,act_apply,show r.val + (t-1-r.val) + 1 = t by omega]
    · intro a _ ha
      have ne : r.val+a.val+1 ≠ t := fun e => ha (Fin.ext (by simp; omega))
      simp [line,ne]
    · simp
  · rw [window,dif_neg lt,map_zero,Pi.zero_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ne : r.val + a.val + 1 ≠ t := by omega
    simp [line,ne]

lemma blank (F : Probe H A C) (w : J → I → H) (x : Fin L × I → A)
    (r : Fin L) (j : J) (t : ℕ) (hr : t ≤ r.val) :
    ∑ i, F (line L t w (r,j) i) (x i) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have ne : r.val+i.1.val+1 ≠ t := by omega
  simp [line,ne]

omit [Fintype I] in
lemma high (x : Fin L × I → A) (a : ℕ) (ha : L ≤ a) : window x a = 0 := dif_neg ha.not_gt

def path (D : ℕ) (x : Fin L × I → A) (t : ℕ) : I → A :=
  if t < L then window x (L-1-t) + window x (2*L-D-1-t)
  else window x (L-1-D) - window x (L-1)

omit [Fintype I] in
lemma path_end (D : ℕ) (x : Fin L × I → A) (len : 2*D < L) :
    path D x L = path D x D - path D x 0 := by
  rw [path,if_neg (by omega),path,if_pos (by omega),path,if_pos (by omega)]
  rw [high x (2*L-D-1-D) (by omega),high x (2*L-D-1-0) (by omega)]
  simp

omit [Fintype I] in
lemma path_zero (D : ℕ) (x : Fin L × I → A) (len : 2*D < L)
    (z : ∀ i ≤ L, path D x i = 0) : ∀ i, x i = 0 := by
  have e (i : ℕ) (hi : i < L) : window x i + window x (L-D+i) = 0 := by
    have a := z (L-1-i) (by omega)
    rwa [path,if_pos (by omega),show L-1-(L-1-i) = i by omega,
      show 2*L-D-1-(L-1-i) = L-D+i by omega] at a
  have above (i : ℕ) (hi : D ≤ i) : window x i = 0 := by
    by_cases lt : i < L
    · simpa only [high x (L-D+i) (by omega),add_zero] using e i lt
    · exact high x i (by omega)
  rintro ⟨t,i⟩
  have a := e t.val t.isLt
  rw [above (L-D+t.val) (by omega),add_zero] at a
  simpa [window,t.isLt] using congrFun a i

end
end BlockDescent
