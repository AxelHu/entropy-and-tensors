import PricedCover.Cover

/-! Team decompositions interpolate between ordinary zero boxes and
sums of one-label slices. Every summand is additive separately. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V]
  (c : (I → V) → ℕ)

structure Multi (T : Form p m I V) : Prop where
  input : ∀ x i u v z, T (update x i (u+v)) z =
      T (update x i u) z + T (update x i v) z
  tag : ∀ x z w, T x (z+w) = T x z + T x w

omit [Fintype V] in
lemma edge_multi (e : I → V) : Multi (edge (m:=m) (p:=p) c e) := by
  classical
  constructor
  · intro x i u v z
    have eq (y : V → Cyc p m) :
        edge c e (update x i y) z =
        ((∏ j ∈ univ.erase i, x j (e j)) * y (e i)) * (p^(m-c e) • z e) := by
      unfold edge
      rw [←prod_erase_mul _ _ (mem_univ i),update_self]
      congr 2
      exact prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
    rw [eq,eq,eq,Pi.add_apply,mul_add,add_mul]
  · intro x z w
    simp only [edge,Pi.add_apply,smul_add,mul_add]

lemma tensor_multi : Multi (tensor (m:=m) (p:=p) c) := by
  constructor
  · intro x i u v z
    simp only [tensor,(edge_multi c _).input,sum_add_distrib]
  · intro x z w
    simp only [tensor,(edge_multi c _).tag,sum_add_distrib]

def localScale (s : Finset I) (t : I → ℕ) (x : Data p m I V) : Data p m I V :=
  fun i => if i ∈ s then p^(t i) • x i else x i

def DataMulti (T : Data p m I V → Cyc p m) : Prop :=
  ∀ x i u v, T (update x i (u+v)) = T (update x i u) + T (update x i v)

omit [Fintype I] [Fintype V] in
lemma data_scale {T : Data p m I V → Cyc p m} (h : DataMulti T) (s : Finset I) (t : I → ℕ)
    (x : Data p m I V) :
    T (localScale s t x) = p^(∑ i ∈ s, t i) • T x := by
  induction s using Finset.induction_on with
  | empty =>
    have e : localScale ∅ t x = x := by ext i; simp [localScale]
    rw [e,sum_empty,pow_zero,one_smul]
  | @insert i s hi ih =>
    let y := localScale s t x
    have eq : localScale (insert i s) t x = update y i (p^(t i) • y i) := by
      funext j
      by_cases e : j = i
      · subst j;simp [localScale,y,hi]
      · simp [localScale,y,e,update_of_ne]
    let add := AddMonoidHom.mk' (fun v => T (update y i v)) (fun u v => h y i u v)
    have e : T (update y i (p^(t i) • y i)) = p^(t i) • T (update y i (y i)) :=
      map_nsmul add _ _
    rw [eq,e,update_eq_self,sum_insert hi,pow_add,mul_smul]
    exact congrArg (fun u => p^(t i) • u) ih

omit [Fintype I] [Fintype V] in
lemma multi_scale {T : Form p m I V} (h : Multi T) (s : Finset I) (t : I → ℕ)
    (x : Data p m I V) (z : Tags p m I V) :
    T (localScale s t x) z = p^(∑ i ∈ s, t i) • T x z :=
  data_scale (T:=fun y => T y z) (fun y i u v => h.input y i u v z) s t x

def Vanishes (K : I → Obs p m V) (L : Obs p m (I → V)) (s : Finset I)
    (T : Form p m I V) := ∀ x, (∀ i ∈ s, x i ∈ K i) → ∀ z ∈ L, T x z = 0

def Decodes (K : I → Obs p m V) (L : Obs p m (I → V))
    (F : Family I) (T : Form p m I V) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (A : J → Form p m I V),
    (∀ j, Multi (A j)) ∧ (∀ j, ∃ s ∈ F, Vanishes K L s (A j)) ∧
    ∀ x z, T x z = ∑ j, A j x z

lemma scale_zero {r t : ℕ} (h : r ≤ t) {z : Cyc p m} (h₀ : p^r • z = 0) : p^t • z = 0 := by
  rw [←Nat.sub_add_cancel h,pow_add,mul_smul,h₀,smul_zero]

lemma decoded_test (K : I → Obs p m V) (L : Obs p m (I → V))
    (F : Family I) (h : Decodes K L F (tensor c)) : Serves c K L (gain F) := by
  obtain ⟨J,f,A,ha,hv,eq⟩ := h
  intro x t hx z hz
  rw [eq x z,smul_sum]
  apply sum_eq_zero
  intro j _
  obtain ⟨s,hs,v⟩ := hv j
  apply scale_zero (le_sup (f:=fun a => ∑ i ∈ a, t i) hs)
  rw [←multi_scale (ha j) s t x z]
  exact v _ (by intro i hi;simpa [localScale,hi] using hx i) z hz

end
end PricedCover
