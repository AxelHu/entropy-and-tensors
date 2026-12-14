import LayerPacking.Sandwich

/-! Bisection with a rotating idle slot. Relative costs in the two children
add, since their cuts are taken below a common parent. -/
namespace LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def Bridge (p : ℕ) (T : Tri X Y Z W) (N : ℕ) (r s u : ℝ) :=
  ∀ {a b : ℕ}, a < b → b-a ≤ N →
    ∀ {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z},
      Valid p T U V L a → Valid p T U V L b →
      ∃ (A : Submodule ℤ X) (B : Submodule ℤ Y) (C : Submodule ℤ Z),
        A ≤ U ∧ B ≤ V ∧ C ≤ L ∧
        (cod p A - cod p U) + (cod p B - cod p V) + (cod p C - cod p L) ≤
        b * (r * width p a b U + s * width p a b V + u * width p a b L) ∧
        ∀ t, a ≤ t → t ≤ b → Valid p T A B C t

variable {T : Tri X Y Z W} {N : ℕ} {r s u : ℝ}

lemma Valid.turn {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z} {t : ℕ}
    (h : Valid p T U V L t) : Valid p (rotate T) L U V t :=
  fun z hz x hx y hy => h x hx y hy z hz

lemma bridge_base : Bridge p T 1 0 0 0 := by
  intro a b _ hn U V L ha hb
  refine ⟨U,V,L,le_rfl,le_rfl,le_rfl,by simp,?_⟩
  intro t h₁ h₂
  rcases show t = a ∨ t = b by omega with rfl|rfl <;> assumption

lemma bridge_account {t b x y z w x' y' w' : ℝ}
    (ht : 0 ≤ t) (hb : t ≤ b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : w + w' ≤ z) (hx₁ : x ≤ x') (hy₁ : y ≤ y')
    {x'' y'' : ℝ} (hx₂ : x'' ≤ x') (hy₂ : y'' ≤ y') :
    t*(r*w+s*x+u*y) + b*(r*w'+s*x''+u*y'') + b*x' + b*y' ≤
      b*((1+2*s)*x' + (1+2*u)*y' + r*z) := by
  have h : 0 ≤ r*w+s*x+u*y := by positivity
  have h₁ : (r*w+s*x+u*y) + (r*w'+s*x''+u*y'') + x' + y' ≤
      (1+2*s)*x' + (1+2*u)*y' + r*z := by
    linarith [mul_le_mul_of_nonneg_left hc hr,
      mul_le_mul_of_nonneg_left hx₁ hs,mul_le_mul_of_nonneg_left hx₂ hs,
      mul_le_mul_of_nonneg_left hy₁ hu,mul_le_mul_of_nonneg_left hy₂ hu]
  linarith [mul_le_mul_of_nonneg_right hb h,mul_le_mul_of_nonneg_left h₁ (ht.trans hb)]

variable [Finite X] [Finite Y] [Finite Z]
set_option maxHeartbeats 800000 in
lemma bridge_step (hp : p.Prime) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (h : Bridge p (rotate T) N r s u) : Bridge p T (2*N) (1+2*s) (1+2*u) r := by
  intro a b hab hn U V L ha hb
  by_cases h₀ : b-a ≤ 1
  · refine ⟨U,V,L,le_rfl,le_rfl,le_rfl,?_,?_⟩
    · have h₁ := width_nonneg (p:=p) U hab
      have h₂ := width_nonneg (p:=p) V hab
      have h₃ := width_nonneg (p:=p) L hab
      simp only [sub_self,zero_add]; positivity
    intro i ih hi
    rcases show i = a ∨ i = b by omega with rfl|rfl <;> assumption
  let t := (a+b)/2
  have hat : a < t := by unfold t;omega
  have htb : t < b := by unfold t;omega
  obtain ⟨D,hd,cd,dl,dr,ed⟩ := patch hp U hat htb
  obtain ⟨E,he,ce,el,er,ee⟩ := patch hp V hat htb
  have hmid := splice hat htb ha hb ed ee he
  obtain ⟨C,A,B,hc,hA,hB,c,f⟩ := h hat (by unfold t;omega) (ha.mono hd he le_rfl).turn hmid.turn
  obtain ⟨C',A',B',hc',hA',hB',c',f'⟩ := h htb (by unfold t;omega) hmid.turn (hb.mono hd he le_rfl).turn
  refine ⟨A ⊓ A', B ⊓ B', C ⊓ C', inf_le_left.trans (hA.trans hd),inf_le_left.trans (hB.trans he),
    inf_le_left.trans hc,?_,?_⟩
  · have hbound := bridge_account (Nat.cast_nonneg (α:=ℝ) t) (Nat.cast_le.mpr htb.le)
      hr hs hu (width_nonneg L hat) (width_nonneg D hat) (width_nonneg E hat)
      (width_split (p:=p) (b:=b) L t) dl el dr er
    linarith only [hbound,c,c',cd,ce,cod_mod (p:=p) hA hA',cod_mod (p:=p) hB hB',
      cod_mod (p:=p) hc hc']
  intro i il ir x hx y hy z hz
  rcases le_total i t with hi|hi
  · exact f _ il hi z (mem_depth.mp hz).1 x (mem_depth.mp hx).1 y (mem_depth.mp hy).1
  · exact f' _ hi ir z (mem_depth.mp hz).2 x (mem_depth.mp hx).2 y (mem_depth.mp hy).2

end
end LayerPacking
