import CountableCorner.Patchwork

/-! At a non-field germ every countable intersection of clopen
neighbourhoods must again contain a clopen neighbourhood. -/
namespace CountableCorner
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

def PPoint (m : Ideal R) : Prop :=
  ∀ e : ℕ → R, (∀ i, Off m (e i)) → ∃ u, Off m u ∧ ∀ i, e i * u = u

def loci (a : R) (e : ℕ → R) :=
  Submodule.prod (Ideal.span ({a} : Set R)) (Ideal.span (Set.range (fun n => 1-e n)))

lemma vanishes (hm : m.IsPrime) (e : ℕ → R) (h : ∀ n, Off m (e n))
    {x : R} (k : x ∈ Ideal.span (Set.range (fun n => 1-e n))) :
    GermZero m x := by
  induction k using Submodule.span_induction with
  | mem y l =>
    obtain ⟨n,rfl⟩ := l
    exact ⟨e n,(h n).1,by rw [mul_sub,mul_one,(h n).2,sub_self]⟩
  | zero => exact ⟨1,hm.one_notMem,mul_zero _⟩
  | add y z _ _ l k =>
    obtain ⟨s,ns,g⟩ := l
    obtain ⟨t,nt,w⟩ := k
    exact ⟨s*t,hm.mul_notMem ns nt,by rw [mul_add,mul_right_comm,g,zero_mul,zero_add,mul_assoc,w,mul_zero]⟩
  | smul r y _ l =>
    obtain ⟨s,ns,g⟩ := l
    exact ⟨s,ns,by rw [smul_eq_mul,mul_left_comm,g,mul_zero]⟩

lemma point (hm : m.IsMaximal) (d : RegularPowers R)
    (h : ∀ a : R, ∀ e : ℕ → R, GoodPlane (loci a e)) (bad : ¬FieldAt m) :
    PPoint m := by
  unfold FieldAt at bad
  push Not at bad
  obtain ⟨a,ha,z⟩ := bad
  intro e u
  obtain ⟨x,n,t⟩ := h a e m hm
  have n' : x.1 ∉ m := by
    apply n.resolve_right
    intro w
    have v : (a,0) ∈ loci a e := ⟨Ideal.mem_span_singleton.mpr dvd_rfl,Ideal.zero_mem _⟩
    obtain ⟨s,ns,p⟩ := vanishes hm.isPrime e u (x := a*x.2) (t _ v).1.2
    exact z ⟨s*x.2,hm.isPrime.mul_notMem ns w,by rw [mul_assoc,mul_comm x.2,p]⟩
  obtain ⟨f,hf,b,hb⟩ := patch d hm.isPrime n'
  obtain ⟨g,hg,k,j⟩ := kill_pow d hm.isPrime ha
  refine ⟨g*f,⟨hm.isPrime.mul_notMem hg.1 hf.1,by rw [mul_mul_mul_comm,hg.2,hf.2]⟩,fun i => ?_⟩
  have l : (0,1-e i) ∈ loci a e :=
    ⟨Ideal.zero_mem _,Ideal.subset_span (Set.mem_range_self i)⟩
  have o : a ∣ (1-e i)*x.1 := Ideal.mem_span_singleton.mp (t _ l).2.1
  have v : a ∣ g*f*(1-e i) := by
    rw [show g*f*(1-e i) = ((1-e i)*x.1)*(g*b) by rw [hb];ring]
    exact dvd_mul_of_dvd_left o _
  let y := g*f*(1-e i)
  have y2 : y*y = y := by
    have b : (1-e i)*(1-e i) = 1-e i := by
      rw [mul_sub,mul_one,sub_mul,one_mul,(u i).2,sub_self,sub_zero]
    unfold y
    rw [mul_mul_mul_comm,b,mul_mul_mul_comm,hg.2,hf.2]
  obtain ⟨c,hc⟩ := pow_dvd_pow_of_dvd v k
  have yy : y=y*y^k := by
    clear hc j
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,←mul_assoc,←ih,y2]
  have zero : y=0 := by
    calc
      _ = y*y^k := yy
      _ = f*(1-e i)*c*(g*a^k) := by rw [show y^k = a^k*c from hc];unfold y;ring
      _ = 0 := by rw [j,mul_zero]
  change g*f*(1-e i) = 0 at zero
  rw [mul_sub,mul_one,sub_eq_zero] at zero
  rw [mul_comm,←zero]

end
end CountableCorner
