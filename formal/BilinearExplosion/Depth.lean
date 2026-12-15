import BilinearExplosion.Spoke

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable {T : Type} [AddCommGroup T]
  {f g : T → K} {i j : ℕ}

def shift (u : T) (f : T → K) : T → K := fun x => f (x+u)

def Depth : ℕ → (T → K) → Prop
  | 0, F => ∀ x y, F x = F y
  | n+1, F => ∀ u, Depth n (shift u F - F)

lemma depth_const (a : K) (n : ℕ) : Depth n (fun _ : T => a) := by
  induction n generalizing a with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    rw [Depth]
    intro u
    have h : shift u (fun _ : T => a) - (fun _ => a) = fun _ => (0:K) := by ext; simp [shift]
    rw [h]
    apply ih

lemma Depth.shifted (h : Depth i f) (u : T) : Depth i (shift u f) := by
  induction i generalizing f with
  | zero =>
    rw [Depth] at *
    exact fun x y => h _ _
  | succ i ih =>
    rw [Depth] at *
    intro v
    have e : shift v (shift u f) - shift u f = shift u (shift v f - f) := by
      ext x; simp only [Pi.sub_apply,shift]; rw [add_right_comm x]
    rw [e]
    exact ih (h _)

lemma Depth.add (h : Depth i f) (k : Depth i g) : Depth i (f+g) := by
  induction i generalizing f g with
  | zero =>
    rw [Depth] at *
    exact fun x y => by simp [h x y,k x y]
  | succ i ih =>
    rw [Depth] at *
    intro u
    rw [show shift u (f+g) - (f+g) = (shift u f - f) + (shift u g - g) by
      ext; simp [shift]; abel]
    exact ih (h u) (k u)

lemma Depth.mul (h : Depth i f) (k : Depth j g) : Depth (i+j) (f*g) := by
  induction i generalizing f g j with
  | zero =>
    rw [zero_add]
    rw [Depth] at h
    induction j generalizing g with
    | zero =>
      rw [Depth] at *
      exact fun x y => by simp [h x y,k x y]
    | succ j ih =>
      rw [Depth] at *
      intro u
      rw [show shift u (f*g) - f*g = f * (shift u g - g) by
        ext x; simp [shift,h (x+u) x,mul_sub]]
      exact ih (k u)
  | succ i ih =>
    induction j generalizing g with
    | zero =>
      rw [Nat.add_zero,Depth]
      have k0 := k
      rw [Depth] at h
      rw [Depth] at k
      intro u
      rw [show shift u (f*g) - f*g = (shift u f - f) * g by
        ext x; simp [shift,k (x+u) x,sub_mul]]
      exact ih (h u) k0
    | succ j hj =>
      have h0 := h
      rw [Depth] at h0
      rw [Nat.add_succ,Depth]
      intro u
      rw [show shift u (f*g) - f*g = (shift u f - f)*shift u g + f*(shift u g - g) by
        ext; simp [shift]; ring]
      apply Depth.add
      · rw [Nat.succ_add,←Nat.add_succ]
        exact ih (h0 u) (k.shifted u)
      rw [Depth] at k
      exact hj (k u)

end BilinearExplosion
end
