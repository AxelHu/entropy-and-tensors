import QuotientBaer.Translate
import CountableCorner.Baer

/-! Separating two families modulo an ideal. The local units need not
be idempotent, and no regularity hypothesis will be used. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


namespace Clash
open Filter Classical
variable {H : Ideal R} {X Y : Set R} {x y : R} {e : ℕ → R}

def barrier (H : Ideal R) (Y : Set R) : Ideal R where
  carrier := {u | ∀ y ∈ Y, u*y ∈ H}
  zero_mem' := by simp
  add_mem' := by
    intro u v a b y h
    rw [add_mul];exact H.add_mem (a y h) (b y h)
  smul_mem' := by
    intro r u a y h
    rw [smul_eq_mul,mul_assoc];exact H.mul_mem_left _ (a y h)

def inside (H : Ideal R) (Y : Set R) : Ideal R where
  carrier := {x | ∃ u ∈ barrier H Y, (1-u)*x ∈ H}
  zero_mem' := ⟨0,(barrier _ _).zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨u,a,p⟩ ⟨v,b,q⟩
    refine ⟨u+(1-u)*v,(barrier H Y).add_mem a ((barrier H Y).mul_mem_left _ b),?_⟩
    rw [show (1-(u+(1-u)*v))=(1-u)*(1-v) by ring,mul_add,mul_right_comm _ _ x,
      mul_assoc (1-u) (1-v)]
    exact H.add_mem (H.mul_mem_right _ p) (H.mul_mem_left _ q)
  smul_mem' := by
    rintro r x ⟨u,a,p⟩
    exact ⟨u,a,by rw [smul_eq_mul,mul_left_comm];exact H.mul_mem_left _ p⟩

def rows (X Y : Set R) : Submodule R (R × R) :=
  span R ((fun x => (x,x)) '' X ∪ (fun y => (y,(0:R))) '' Y)

lemma consistent (h : X ⊆ inside H Y) : Consistent H (rows X Y) := by
  intro z hz
  have u : z.2 ∈ inside H Y ∧ ∀ t ∈ barrier H Y, t*(z.1-z.2) ∈ H := by
    induction hz using Submodule.span_induction with
    | mem a q =>
      rcases q with ⟨x,hx,rfl⟩|⟨y,hy,rfl⟩
      · exact ⟨h hx,by simp⟩
      exact ⟨(inside _ _).zero_mem,fun t ht => by rw [sub_zero];exact ht y hy⟩
    | zero => simp
    | add a b _ _ l r =>
      refine ⟨(inside H Y).add_mem l.1 r.1,fun t ht => ?_⟩
      rw [Prod.fst_add,Prod.snd_add,add_sub_add_comm,mul_add]
      exact H.add_mem (l.2 t ht) (r.2 t ht)
    | smul c a _ l =>
      refine ⟨(inside H Y).smul_mem c l.1,fun t ht => ?_⟩
      rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,←mul_sub,mul_left_comm]
      exact H.mul_mem_left _ (l.2 t ht)
  intro n
  obtain ⟨t,ht,p⟩ := u.1
  convert H.add_mem p (H.sub_mem (H.mul_mem_left t n) (u.2 t ht)) using 1
  ring

lemma separate (b : Baer R) (sx : X.Countable) (sy : Y.Countable)
    (g : ∀ x ∈ X, x*x=x ∧ ∀ y ∈ Y, x*y=0) :
    ∃ t : R, (∀ x ∈ X, x*t=x) ∧ ∀ y ∈ Y, y*t=0 := by
  have c : CG (rows X Y) := cg_span ((sx.image _).union (sy.image _))
  have h : X ⊆ inside ⊥ Y := by
    intro x hx
    exact ⟨x,(g x hx).2,by rw [sub_mul,one_mul,(g x hx).1,sub_self];exact Submodule.zero_mem _⟩
  have l := consistent h
  obtain ⟨t,ht⟩ := b _ c (fun z hz v => l z hz v)
  exact ⟨t,fun x hx => ht (x,x) (subset_span (.inl ⟨_,hx,rfl⟩)),
    fun y hy => ht (y,0) (subset_span (.inr ⟨_,hy,rfl⟩))⟩

end Clash
end
end QuotientBaer
