import ArityCost.Focus

/-! The actual test is one map into one cyclic group. Each term
uses a fixed set of observed slots and one spare diagonal. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

def grow (p : ℕ) (l : a ≤ M) : Cyc p a →+ Cyc p M :=
  ZMod.lift (p^a) ⟨{
                 toFun := fun z => (((p:ℤ)^(M-a)*z:ℤ) : Cyc p M),
                 map_zero' := by simp,
                 map_add' := by intro x y;simp [mul_add]},by
    change (((p:ℤ)^(M-a)*((p^a:ℕ):ℤ):ℤ) : Cyc p M) = 0
    rw [dv.cast,Nat.cast_pow,←pow_add,Nat.sub_add_cancel l]
    exact dvd_refl _⟩

omit [NeZero p] in
lemma grow_cast (l : a ≤ M) (z : ℤ) :
    grow p l (z : Cyc p a) = (((p:ℤ)^(M-a)*z:ℤ) : Cyc p M) := by
  unfold grow;rw [ZMod.lift_coe];rfl

omit [NeZero p] in
lemma grow_faithful (hp : p.Prime) (l : a ≤ M) (x : Cyc p a)
    (z : grow p l x = 0) : x = 0 := by
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective x
  rw [grow_cast,dv.cast] at z
  exact (dv.cast y).mpr (z.drop hp (by omega))

abbrev mapTo (p a : ℕ) := MultilinearMap ℤ (fun _ : Slots m => h.space p) (Cyc p a)

def choosePort (p : ℕ) [NeZero p] (i : Fin n) (S : Finset (Slots m))
    (r : Rows m n) (s : Slots m) : h.Reader i p :=
  if s ∈ S then h.active i p else h.extra i r p

def diag (p : ℕ) [NeZero p] (i : Fin n) (S : Finset (Slots m)) :
    h.mapTo p (level b m i) :=
  ∑ r : Rows m n, form (h.choosePort p i S r)

def allSets (m : ℕ) := univ.filter fun S : Finset (Slots m) => S.card = m

lemma below (b m : ℕ) (i : Fin n) : level b m i ≤ 2*(m*b) := Nat.sub_le _ _

def joint (p : ℕ) [NeZero p] : h.mapTo p (2*(m*b)) :=
  ∑ i : Fin n, (grow p (below b m i)).toIntLinearMap.compMultilinearMap
    (∑ S ∈ allSets m, h.diag p i S)

lemma eval_joint (x : Slots m → h.space p) : h.joint p x =
    ∑ i, grow p (below b m i) (∑ S ∈ allSets m, h.diag p i S x) := by
  unfold joint
  rw [MultilinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  change grow p (below b m i) ((∑ S ∈ allSets m, h.diag p i S) x) = _
  rw [MultilinearMap.sum_apply]

lemma vanish (x : Slots m → h.space p) (hx : ∀ s, x s ∈ h.box p) :
    h.joint p x = 0 := by
  rw [h.eval_joint]
  refine sum_eq_zero fun i _ => ?_
  rw [←map_zero (grow p (below b m i))]
  congr 1
  refine sum_eq_zero fun S hS => ?_
  have sz := (mem_filter.mp hS).2
  rw [diag,MultilinearMap.sum_apply]
  refine sum_eq_zero fun r _ => ?_
  change (value (marked i) (fun s => (h.choosePort p i S r s).read (x s)) :
    Cyc p (level b m i)) = 0
  rw [dv.cast]
  refine (divisible (p:=p) (b:=4*b) _ _ S (m-n) ?_ ?_).weaken ?_
  · intro s hs
    rw [choosePort,if_pos hs]
    exact h.prime_box _ (hx s)
  · have := card_le_univ (marked i)
    rw [Fintype.card_fin] at this
    have := h.few
    omega
  unfold level
  have s := Nat.mul_le_mul_right b (show 2*m ≤ (m-n)*4 by have := h.few;omega)
  rw [mul_assoc,mul_assoc] at s
  omega

end Scale

end
end ArityCost
