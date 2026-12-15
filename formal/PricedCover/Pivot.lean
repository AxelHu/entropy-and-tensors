import LocalDecoder.Arithmetic

/-! Echelon costs for arbitrary additive observations on a free cyclic module. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

abbrev Obs (p m : ℕ) (V : Type) := Submodule ℤ (V → Cyc p m)

def size (K : Obs p m V) := Nat.card ((V → Cyc p m) ⧸ K)

def reduce (p m : ℕ) : (V → ℤ) →ₗ[ℤ] (V → Cyc p m) where
  toFun x v := (x v : Cyc p m)
  map_add' _ _ := funext fun _ => Int.cast_add _ _
  map_smul' c x := by
    ext v
    change ((c*x v : ℤ) : Cyc p m) = c • (x v : Cyc p m)
    rw [zsmul_eq_mul, Int.cast_mul]

lemma reduce_eq (x : V → ℤ) (v : V) : reduce p m x v = (x v : Cyc p m) := rfl

lemma kill (x : Cyc p m) : p^m • x = 0 := by
  rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]

lemma killVec (x : V → Cyc p m) : p^m • x = 0 :=
  funext fun _ => kill _

def level [Fintype V] (v : V) : ℕ := (Fintype.equivFin V v).val

lemma level_inj [Fintype V] : Injective (level : V → ℕ) :=
  fun _ _ h => (Fintype.equivFin V).injective (Fin.ext h)

variable [Fintype V] (K : Obs p m V)

def Row (v : V) (t : ℕ) : Prop :=
  ∃ x : V → ℤ, p^t • reduce p m x ∈ K ∧ ¬dv p 1 (x v) ∧
    ∀ w, level w < level v → dv p 1 (x w)

lemma fullRow (hp : p.Prime) (v : V) : Row K v m := by
  classical
  refine ⟨fun w => if w = v then 1 else 0, ?_, ?_, ?_⟩
  · rw [killVec];exact K.zero_mem
  · simpa [dv] using (show ¬(p:ℤ) ∣ 1 from by exact_mod_cast hp.not_dvd_one)
  · intro w h
    simp [ne_of_apply_ne level h.ne,dv]

open scoped Classical in
def price (hp : p.Prime) (v : V) : ℕ :=
  Nat.find (show ∃ t, Row K v t from ⟨m,fullRow K hp v⟩)

lemma hasRow (hp : p.Prime) (v : V) : Row K v (price K hp v) := by
  classical
  exact Nat.find_spec _

lemma price_le (hp : p.Prime) (v : V) {t : ℕ} (h : Row K v t) : price K hp v ≤ t := by
  classical
  exact Nat.find_min' _ h

lemma price_bound (hp : p.Prime) (v : V) : price K hp v ≤ m :=
  price_le K hp v (fullRow K hp v)

abbrev Digits (p : ℕ) (a : V → ℕ) := ∀ v, Cyc p (a v)

lemma digits_size (p : ℕ) (a : V → ℕ) :
    Nat.card (Digits p a) = p^(∑ v, a v) := by
  rw [Nat.card_pi];simp only [Cyc,Nat.card_zmod,prod_pow_eq_pow_sum]

lemma exact_digits (hp : p.Prime) (x : V → ℤ)
    (a : reduce p m x ∈ K)
    (hz : ∀ v, dv p (price K hp v) (x v) → x v = 0)
    (t : ℕ) : ∀ v, dv p t (x v) := by
  classical
  induction t with
  | zero => exact fun _ => dv.base _ _
  | succ t ih =>
    choose y hy using (fun v => (ih v).split)
    have eq : x = (p^t : ℕ) • y := funext fun v => by
      rw [hy v, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow]
    rw [eq,map_nsmul] at a
    let D := univ.filter fun v => ¬dv p 1 (y v)
    have zero : ∀ v, dv p 1 (y v) := by
      by_contra! z
      have dn : D.Nonempty := by
        obtain ⟨v,h⟩ := z
        exact ⟨v, mem_filter.mpr ⟨mem_univ _,h⟩⟩
      obtain ⟨v,hv,minv⟩ := exists_min_image D level dn
      have nz := (mem_filter.mp hv).2
      have r : Row K v t := by
        refine ⟨y,a,nz,fun w h => ?_⟩
        by_contra u
        exact (not_le.mpr h) (minv w (mem_filter.mpr ⟨mem_univ _,u⟩))
      have h₀ := hz v ((ih v).weaken (price_le K hp v r))
      have q : y v = 0 :=
        (mul_eq_zero.mp ((hy v).symm.trans h₀)).resolve_left
          (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))
      exact nz (q.symm ▸ dv.zero p 1)
    intro v
    rw [hy v]
    exact (zero v).scale t

lemma price_cost [NeZero p] (hp : p.Prime) :
    p^(∑ v, price K hp v) ≤ size K := by
  classical
  let rep (z : Digits p (price K hp)) := fun v => ((z v).val:ℤ)
  let g := fun z => K.mkQ (reduce p m (rep z))
  have inj : Injective g := by
    intro z w e
    have a : reduce p m (rep z-rep w) ∈ K := by
      rw [map_sub]; exact (Submodule.Quotient.eq K).mp e
    have h (v) (hz : dv p (price K hp v) ((rep z-rep w) v)) : z v = w v := by
      have u := (dv.cast _).mpr hz
      rw [Pi.sub_apply,Int.cast_sub,sub_eq_zero] at u
      simpa [rep] using u
    have hz : ∀ v, dv p (price K hp v) ((rep z-rep w) v) → (rep z-rep w) v = 0 := by
      intro v d
      simp [rep,h v d]
    exact funext fun v => h v (exact_digits K hp _ a hz _ v)
  rw [←digits_size]
  exact Nat.card_le_card_of_injective g inj

end
end PricedCover
