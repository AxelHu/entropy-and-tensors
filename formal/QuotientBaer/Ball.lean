import QuotientBaer.Fixer

/-! In a zero-dimensional chain ring the annihilator balls are
cofinal in every decreasing nest without a smallest ball. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


structure Chain (R : Type u) [CommRing R] : Prop where
  total : ∀ x y : R, x ∣ y ∨ y ∣ x
  nil : ∀ a : R, ¬IsUnit a → IsNilpotent a

lemma Chain.compare (l : Chain R) (I J : Ideal R) : I ≤ J ∨ J ≤ I := by
  by_cases c : I ≤ J
  · exact Or.inl c
  obtain ⟨x,hx,nx⟩ := Set.not_subset.mp c
  refine Or.inr (fun y hy => ?_)
  obtain ⟨t,rfl⟩ := (l.total x y).resolve_right (by
    rintro ⟨u,rfl⟩
    exact nx (J.mul_mem_right _ hy))
  exact I.mul_mem_right _ hx

lemma Chain.cut (l : Chain R) {x y : R} (n : ¬x ∣ y) (I : Ideal R) (h : y ∉ I) :
    ∃ r : R, r*x ∈ I ∧ r*y ∉ I := by
  obtain ⟨b,rfl⟩ := (l.total x y).resolve_left n
  have q : ¬IsUnit b := fun i => n (by
    obtain ⟨u,t⟩ := isUnit_iff_exists_inv.mp i
    exact ⟨u,by rw [mul_assoc,t,mul_one]⟩)
  obtain ⟨k,v⟩ := l.nil _ q
  by_contra u
  push Not at u
  have b (i : ℕ) (ci : b^i*y ∈ I) : y ∈ I := by
    induction i with
    | zero => simpa using ci
    | succ i ih =>
      rw [pow_succ,mul_assoc,mul_comm b y] at ci
      exact ih (u _ ci)
  exact h (b k (by rw [v,zero_mul];exact I.zero_mem))

lemma Chain.bridge (l : Chain R) {K : Ideal R} (u : J < I) (v : K < J) :
    ∃ r : R, (∀ x ∈ K, r*x=0) ∧ ∀ x : R, r*x=0 → x ∈ I := by
  obtain ⟨y,hy,ny⟩ := Set.not_subset.mp u.not_ge
  obtain ⟨z,hz,nz⟩ := Set.not_subset.mp v.not_ge
  have n : ¬z ∣ y := by rintro ⟨t,rfl⟩;exact ny (J.mul_mem_right _ hz)
  obtain ⟨r,rz,ry⟩ := l.cut n ⊥ (fun e => ny (by
    rw [show y = 0 from e];exact J.zero_mem))
  refine ⟨r,?_,?_⟩
  · intro x hx
    obtain ⟨a,rfl⟩ := (l.total z x).resolve_right (by
      rintro ⟨t,rfl⟩;exact nz (K.mul_mem_right _ hx))
    rw [←mul_assoc,show r*z=0 from rz,zero_mul]
  intro x rx
  obtain ⟨a,rfl⟩ := (l.total y x).resolve_right (by
    rintro ⟨t,rfl⟩;apply ry;rw [←mul_assoc,rx,zero_mul];exact Submodule.zero_mem _)
  exact I.mul_mem_right _ hy

def Spherical (R : Type u) [CommRing R] : Prop :=
  ∀ (J : ℕ → Ideal R) (x : ℕ → R), (∀ i j, J i ≤ J j → x i - x j ∈ J j) →
    ∃ t : R, ∀ i, t - x i ∈ J i

lemma Chain.sphere (l : Chain R) (h : Fixer R) : Spherical R := by
  intro J x w
  by_cases n : ∃ i, ∀ j, J i ≤ J j
  · obtain ⟨i,d⟩ := n
    exact ⟨x i,fun j => w i j (d _)⟩
  push Not at n
  choose g u using n
  have b (i) : J (g i) < J i := lt_of_le_not_ge ((l.compare _ _).resolve_left (u i)) (u i)
  choose r lo hi using fun i => l.bridge (b i) (b (g i))
  let f (i) := x (g (g i))
  have c (i j) (v : r i ∣ r j) : r j * f i = r j * f j := by
    rw [←sub_eq_zero,←mul_sub]
    rcases l.compare (J (g (g i))) (J (g (g j))) with k|k
    · exact lo j _ (w _ _ k)
    obtain ⟨a,t⟩ := v
    rw [t,mul_right_comm,show r i*(f i-f j) = 0 from lo i _ (by
      rw [←neg_sub];exact (J _).neg_mem (w _ _ k)),zero_mul]
  obtain ⟨t,s⟩ := h r f (fun i j => (l.total (r i) (r j)).imp
    (fun z => ⟨z,c i j z⟩) (fun z => ⟨z,c j i z⟩))
  refine ⟨t,fun i => ?_⟩
  have a := hi i (t-f i) (by rw [mul_sub,s,sub_self])
  have q : f i-x i ∈ J i := w _ _ ((b _).le.trans (b i).le)
  simpa using (J i).add_mem a q

end
end QuotientBaer
