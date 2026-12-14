import CountableCorner.Stalk
import LayerCriterion.Alternation

/-! All countable rows of orthogonal idempotents must be patchable,
including arbitrary coefficients on the patches. -/
namespace CountableCorner
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R]

structure Parcel (e : ℕ → R) : Prop where
  square : ∀ i, e i * e i = e i
  disj : ∀ i j, i ≠ j → e i * e j = 0

def Paste (R : Type*) [CommRing R] : Prop :=
  ∀ e : ℕ → R, Parcel e → ∀ a : ℕ → R, ∃ x : R, ∀ i, e i * x = e i * a i

def GoodPlane (U : Submodule R (R × R)) : Prop :=
  ∀ m : Ideal R, m.IsMaximal → ∃ x : R × R, (x.1 ∉ m ∨ x.2 ∉ m) ∧ Profile.Hits U x

lemma good {U : Submodule R (R × R)} (h : SplitImage (Profile.p U)) : GoodPlane U := by
  intro m hm
  by_cases k : ∀ u ∈ U, u.1 ∈ m ∧ u.2 ∈ m
  · exact Profile.primitive_of_image U k h hm.isPrime
  push Not at k
  obtain ⟨x,hx,l⟩ := k
  exact ⟨x,by tauto,fun u _ => ⟨U.smul_mem _ hx,U.smul_mem _ hx⟩⟩

variable (e a : ℕ → R)

def graph := span R (Set.range fun n => (e n,e n * a n))

lemma at_graph (p : Parcel e) (y : R × R) (h : y ∈ graph e a) (i : ℕ) :
    e i * y.2 = e i * y.1 * a i := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n,rfl⟩ := hx
    change e i * (e n * a n) = e i * e n * a i
    by_cases l : i=n
    · simp [l,mul_assoc]
    rw [←mul_assoc,p.disj _ _ l,zero_mul,zero_mul]
  | zero => simp
  | add x y _ _ h k => simp only [Prod.fst_add,Prod.snd_add,mul_add,add_mul,h,k]
  | smul r x _ h =>
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    rw [mul_left_comm,h];ring

def adapters : Ideal R where
  carrier := {u | ∃ v, ∀ i, e i * v = e i * u * a i}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨u,h⟩ ⟨v,k⟩
    exact ⟨u+v,by intro i; rw [mul_add,h,k,mul_add,add_mul]⟩
  smul_mem' := by
    rintro r x ⟨u,h⟩
    exact ⟨r*u,by intro i;rw [smul_eq_mul,mul_left_comm,h];ring⟩

lemma in_adapter (d : RegularPowers R) (p : Parcel e) (g : GoodPlane (graph e a))
    (m : Ideal R) (hm : m.IsMaximal) : ¬ adapters e a ≤ m := by
  obtain ⟨x,h,t⟩ := g m hm
  have f (i : ℕ) : e i * x.2 = e i * x.1 * a i := by
    have s : (e i,e i * a i) ∈ graph e a := subset_span (Set.mem_range_self i)
    have q := at_graph e a p _ (t _ s).1 i
    change e i * (e i * x.2) = e i * (e i * x.1) * a i at q
    rwa [←mul_assoc,←mul_assoc,p.square] at q
  intro l
  have v : x.1 ∈ m := l (show x.1 ∈ adapters e a from ⟨x.2,f⟩)
  have u := h.resolve_left (not_not_intro v)
  obtain ⟨b,hb,k,w⟩ := kill_pow d hm.isPrime v
  have b2 : b * x.2^k ∈ adapters e a := by
    refine ⟨0,fun i => ?_⟩
    have t := congrArg (fun z => b*z^k) (f i)
    simp only [mul_pow] at t
    have q : e i * (b*x.2^k) = 0 := by
      by_cases n : k = 0
      · subst k;simp at w;rw [w,zero_mul,mul_zero]
      have a' : e i^k = e i := by
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n
        clear t w n
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ,ih,p.square]
      rw [a',←mul_assoc b,←mul_assoc b,mul_assoc b (e i),mul_left_comm b (e i),mul_left_comm b (e i),w] at t
      simpa using t
    rw [q,mul_zero,zero_mul]
  have u' : x.2^k ∉ m := by
    intro h
    exact u (hm.isPrime.mem_of_pow_mem _ h)
  exact hm.isPrime.mul_notMem hb.1 u' (l b2)

lemma paste (d : RegularPowers R) (h : ∀ e a : ℕ → R, GoodPlane (graph e a)) :
    Paste R := by
  intro e p a
  have t : adapters e a = ⊤ := by
    by_contra n
    obtain ⟨m,hm,k⟩ := Ideal.exists_le_maximal _ n
    exact in_adapter e a d p (h e a) m hm k
  obtain ⟨v,g⟩ := (show (1:R) ∈ adapters e a by rw [t];trivial)
  exact ⟨v,by simpa using g⟩

end
end CountableCorner
