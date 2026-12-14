import CharacterProfile.Scales

/-! Two-sided finite theorem. All constants are independent of the ambient
group, the size of its centre and its isoclinism class. -/
noncomputable section
namespace CharacterProfile
open Finset PriceDigits DigitTPP QuadraticTPP
open scoped Classical
universe u

variable {W : Type*} [Fintype W] [AddCommGroup W]

lemma shortFree {m : W → ℕ} (ok : zeroFree id m) (c : W) :
    m c ≤ Fintype.card W := by
  by_contra! lt
  have a := ok (fun j => if j = c then Fintype.card W else 0)
    (fun i => by dsimp; split; · subst i; exact lt.le
                 · exact Nat.zero_le _) (by simp [ite_smul]) c
  simp at a

def value (d m : W → ℕ) := ∏ c, (d c + 1)^m c
def tax (B : ℕ) := ((room B * (B+1)^2)^B)^B
def fee (B e : ℕ) := e^B * ((2*B^2+e)^B)^B

lemma down {m : W → ℕ} (ok : zeroFree id m) (d : W → ℕ) :
    let B := Fintype.card W
    value d m ≤ tax B * ∏ c, (d c / room B).choose (trim (d c / room B) (m c)) := by
  dsimp only
  let C := (room (Fintype.card W) * (Fintype.card W + 1)^2) ^ Fintype.card W
  have hd : tax (Fintype.card W) = ∏ _ : W, C := by simp [tax,C]
  rw [hd,← prod_mul_distrib]
  exact prod_le_prod' (fun i _ => price (shortFree ok i) (d i))

lemma up {m : W → ℕ} (ok : zeroFree id m) (d : W → ℕ) {e : ℕ} (he : 0 < e) :
    let B := Fintype.card W
    e^B * (∏ c, (2*B^2*d c + e)^m c) ≤ fee B e * value d m := by
  dsimp only
  let C := 2 * Fintype.card W ^ 2 + e
  have hd : fee (Fintype.card W) e = e^(Fintype.card W) * (∏ _ : W, C^(Fintype.card W)) :=
    by simp [fee,C]
  rw [hd,value,mul_assoc,← prod_mul_distrib]
  apply Nat.mul_le_mul_left
  refine prod_le_prod' fun i _ => ?_
  have eq : 2 * Fintype.card W ^ 2 * d i + e ≤ C * (d i + 1) := by unfold C;nlinarith
  refine (Nat.pow_le_pow_left eq _).trans ?_
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold C;positivity) (shortFree ok i))

variable {G : Type u} [Group G] [Finite G] (s : Layer G)
  [Fintype (Additive s.W)]

omit [Finite G] in
lemma adjust {l d c r : ℕ} (h : attains G l d) (cmp : c ≤ r*l) : attains G c (r*d) := by
  obtain ⟨I,J,K,fi,fj,fk,x,y,z,t,st⟩ := h
  refine ⟨I,J,K,fi,fj,fk,x,y,z,t,?_⟩
  rw [mul_assoc]
  refine le_trans (Nat.mul_le_mul_left _ cmp) ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ st

theorem scaleLower {Q : ℕ} (f : Circle → Fin Q) (pos : 0 < Q)
    (close : ∀ x y : Circle, f x = f y → ‖(x:ℂ) - (y:ℂ)‖ < 1 / 6)
    (k : ℕ) (budget : 2^k * Nat.card s.W < 3^k)
    (d : Additive s.W → ℕ)
    (deep : ∀ c (T : Finset G), T.card < d c → c ∈ (bracket s).reach T)
    (m : Additive s.W → ℕ) (free : zeroFree id m) :
    attains G (value d m)
      (tax (Fintype.card (Additive s.W)) * (Nat.card s.W * (Q^k)^3)) := by
  let B := Fintype.card (Additive s.W)
  let n (c : Additive s.W) := d c / room B
  have a (c) (h : 0 < n c) : (bracket s).persistent c (d c - 1) := by
    intro T ht
    have pos' := lt_of_lt_of_le h (Nat.div_le_self _ _)
    exact deep _ _ (by omega)
  exact adjust (fromProbes s f pos close k budget n (fun c => d c - 1) _
    a (fun _ => fits) (fewer free n)) (down free d)

theorem scaleUpper {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (ann : ∀ c : Additive s.W, (p^n) • c = 0)
    (Y : Additive s.W → Finset G)
    (separate : ∀ c, c ≠ 0 → c ∉ (bracket s).reach (Y c))
    {I J K : Type*} [Finite I] [Finite J] [Finite K]
    {x : I → G} {y : J → G} {z : K → G} (t : UniqueTriple x y z) :
    ∃ m : Additive s.W → ℕ, zeroFree id m ∧
      Nat.card I * Nat.card J * Nat.card K ≤ Nat.card G *
        (fee (Fintype.card (Additive s.W)) (p^n) * value (fun c => (Y c).card) m) := by
  obtain ⟨m,h,b⟩ := CharacterProfile.upper s t hn ann Y separate
  exact ⟨m,h,b.trans (Nat.mul_le_mul_left _ (up h _ (pow_pos (Fact.out : p.Prime).pos _)))⟩

end CharacterProfile
