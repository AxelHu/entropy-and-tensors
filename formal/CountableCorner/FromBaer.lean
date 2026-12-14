import CountableCorner.Needle
import CountableCorner.Gluing

/-! Countable self-injectivity forces the P-point condition at every
exceptional germ once the exceptional set is finite. -/
namespace CountableCorner
open Submodule Finset
noncomputable section
universe u
variable {R : Type u} [CommRing R] {e : R}

open LayerCriterion Cardinal
variable {m I J : Ideal R} {p : R}

lemma Baer.cut_at (h : Baer R) (g : CG J) (q : R)
    (k : ∀ x ∈ J, q ∣ x → x = 0) : ∃ t : R, q*t=q ∧ ∀ x ∈ J, x*t = 0 := by
  let U := Submodule.map (LinearMap.inl R R R) J
  let V := R ∙ (q,q)
  have c : CG (U ⊔ V) := (g.map _).sup (cg_span (Set.countable_singleton _))
  have z : GraphLike (U ⊔ V) := by
    intro y hy
    obtain ⟨a,⟨r,hr,rfl⟩,b,hb,rfl⟩ := mem_sup.mp hy
    obtain ⟨t,rfl⟩ := mem_span_singleton.mp hb
    simp only [LinearMap.inl_apply,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul,zero_add]
    intro w
    exact k _ (by rw [←neg_eq_of_add_eq_zero_right w];exact J.neg_mem hr) (dvd_mul_left _ _)
  obtain ⟨t,w⟩ := h _ c z
  exact ⟨t,w (q,q) (mem_sup_right (mem_span_singleton_self _)),
    fun x hx => w (x,0) (mem_sup_left ⟨x,hx,rfl⟩)⟩

lemma Baer.point (h : Baer R) (d : RegularPowers R) (f : (Bad R).Finite)
    (hm : m.IsMaximal) (w : ¬FieldAt m) : PPoint m := by
  unfold FieldAt at w
  push Not at w
  obtain ⟨p,hp,v⟩ := w
  obtain ⟨q,_,u,_,b⟩ := needle d f hm hp
  have nq : ¬ GermZero m q := fun a => v (germs_zero_of_mul a u hm.isPrime)
  intro e he
  let J := Ideal.span (Set.range fun n => 1-e n)
  have z (x) (hx : x ∈ J) (k : q ∣ x) : x = 0 := by
    apply zero_all
    intro n hn
    by_cases a : n=m
    · subst n;exact vanishes hm.isPrime e he hx
    exact germs_zero_of_mul (b n hn a)
      ⟨1,hn.isPrime.one_notMem,by rw [one_mul];exact k⟩ hn.isPrime
  obtain ⟨t,qt,k⟩ := h.cut_at (J := J) ⟨_,rfl⟩ q z
  have nt : t ∉ m := by
    intro ht
    exact nq ⟨1-t,minus hm.isPrime ht,by rw [sub_mul,one_mul,mul_comm t,qt,sub_self]⟩
  obtain ⟨a,l,r,rfl⟩ := patch d hm.isPrime nt
  refine ⟨_,l,fun i => ?_⟩
  have eq := k (1-e i) (Ideal.subset_span (Set.mem_range_self i))
  rw [sub_mul,one_mul,sub_eq_zero] at eq
  rw [←mul_assoc,←eq]

lemma Intrinsic.localData (h : Intrinsic R) : LocalData R := by
  refine ⟨?_,h.powers,fun _ hm => h.principal hm.isPrime,h.extend.paste,
    h.finite,fun _ hm w => h.extend.point h.powers h.finite hm w⟩
  intro m hm
  obtain ⟨p,hp,u⟩ := h.principal hm.isPrime
  exact (ordered h.powers hm.isPrime hp u).arithmetic

end
end CountableCorner
