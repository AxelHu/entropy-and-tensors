import ArithmeticCloud.Order

/-! Why a primitive opposite-first-letter pair has bounded multiplicity. No ideal factorisation required. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def gen : Bool → Q
  | false => ⟨0, 0, 0, 1⟩
  | true => ⟨0, 0, -1, -1⟩

@[simp] theorem N_gen (a : Bool) : N (gen a) = 2 := by cases a <;> decide

def addTwo (p q : Q) : Q :=
  ⟨p.a+2*q.a,p.b+2*q.b,p.c+2*q.c,p.d+2*q.d⟩

def leader (p : Q) (a : Bool) : Prop := ∃ r : Q, p = addTwo (gen a) r

theorem lead_gen (a : Bool) : leader (gen a) a := by
  refine ⟨⟨0,0,0,0⟩, ?_⟩
  ext <;> simp [addTwo]

theorem lead_product {p : Q} {b : Bool} (a : Bool) (hb : leader p b) :
    leader (gen a * p) a := by
  obtain ⟨q, rfl⟩ := hb
  have e : ∃ r : Q, gen a * gen b = addTwo (gen a) r := by
    refine ⟨⟨((gen a * gen b).a - (gen a).a)/2, ((gen a * gen b).b - (gen a).b)/2,
      ((gen a * gen b).c - (gen a).c)/2, ((gen a * gen b).d - (gen a).d)/2⟩, ?_⟩
    cases a <;> cases b <;> decide
  obtain ⟨w, hw⟩ := e
  let v := gen a * q
  refine ⟨⟨w.a+v.a,w.b+v.b,w.c+v.c,w.d+v.d⟩, ?_⟩
  have h : gen a * addTwo (gen b) q = addTwo (gen a * gen b) v := by
    ext <;> dsimp [v, mul_def, times, addTwo] <;> ring
  rw [h,hw]
  ext <;> dsimp [addTwo] <;> ring

theorem lead_unique {p : Q} {a b : Bool} (ha : leader p a) (hb : leader p b) : a = b := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  have h := congrArg c (hv.symm.trans hw)
  cases a <;> cases b <;> dsimp [addTwo, gen] at h <;> first | rfl | omega

def divisible (n : ℤ) (p : Q) : Prop := ∃ q : Q, p = scale n q

theorem even_gen {z p : Q} {a : Bool} (hp : leader p a) (h : divisible 2 (z*p)) :
    divisible 2 (z*gen a) := by
  obtain ⟨w, rfl⟩ := hp
  obtain ⟨x, hx⟩ := h
  have e : z * addTwo (gen a) w = addTwo (z * gen a) (z*w) := by
    ext <;> dsimp [mul_def, times, addTwo] <;> ring
  rw [e] at hx
  obtain ⟨ha,hb,hc,hd⟩ := Q.ext_iff.mp hx
  dsimp [addTwo, scale] at ha hb hc hd
  refine ⟨⟨x.a-(z*w).a,x.b-(z*w).b,x.c-(z*w).c,x.d-(z*w).d⟩, ?_⟩
  ext <;> dsimp [scale] <;> omega

theorem even_factors {z p q : Q} (hp : leader p false) (hq : leader q true)
    (a : divisible 2 (z*p)) (b : divisible 2 (z*q)) : divisible 2 z := by
  obtain ⟨r, hr⟩ := even_gen hp a
  obtain ⟨s, hs⟩ := even_gen hq b
  obtain ⟨_,_,a₁,a₂⟩ := Q.ext_iff.mp hr
  obtain ⟨_,_,b₁,b₂⟩ := Q.ext_iff.mp hs
  simp [mul_def, times, gen, scale] at a₁ a₂ b₁ b₂
  refine ⟨⟨z.a/2,z.b/2,z.c/2,z.d/2⟩, ?_⟩
  ext <;> dsimp [scale] <;> omega

theorem down {n : ℤ} {p : Q} (h : divisible (2*n) p) : divisible 2 p := by
  obtain ⟨x, hx⟩ := h
  exact ⟨scale n x, by rw [scale_scale, ← hx]⟩

theorem factors {z p q : Q} (hp : leader p false) (hq : leader q true)
    (n : ℕ) (a : divisible (2^n) (z*p)) (b : divisible (2^n) (z*q)) :
    divisible (2^n) z := by
  induction n generalizing z with
  | zero =>
    exact ⟨z, by ext <;> simp [scale]⟩
  | succ n ih =>
    rw [pow_succ'] at a b ⊢
    obtain ⟨v, rfl⟩ := even_factors hp hq (down a) (down b)
    obtain ⟨r, hr⟩ := a
    obtain ⟨s, hs⟩ := b
    rw [scale_mul, ← scale_scale] at hr hs
    obtain ⟨u, hu⟩ := ih (z := v) ⟨r, scale_inj (by decide) hr⟩ ⟨s, scale_inj (by decide) hs⟩
    exact ⟨u, by rw [hu, scale_scale]⟩

theorem associates {p q x y : Q} (n : ℕ)
    (hp : leader p false) (hq : leader q true) (hpn : N p = 2^n)
    (hxn : N x = 2^n) (he : bar p * q = bar x * y) :
    ∃ v, N v = 1 ∧ x = v*p ∧ y = v*q := by
  let z := x * bar p
  have a : z * p = scale (2^n) x := by
    rw [show z = x * bar p from rfl, assoc, bar_self, hpn, mul_scale, mul_one]
  have b : z * q = scale (2^n) y := by
    rw [show z = x * bar p from rfl, assoc, he, ← assoc, self_bar, hxn, scale_mul, one_mul]
  obtain ⟨v,hv⟩ := factors (z := z) hp hq n ⟨x,a⟩ ⟨y,b⟩
  rw [hv, scale_mul] at a b
  have hne : (2 : ℤ)^n ≠ 0 := pow_ne_zero n (by decide)
  have ex := scale_inj hne a.symm
  have ey := scale_inj hne b.symm
  rw [ex,N_mul,hpn] at hxn
  exact ⟨v, mul_right_cancel₀ hne (hxn.trans (show (2 : ℤ)^n = 1 * 2^n by ring)), ex, ey⟩

end Q

end ArithmeticCloud
