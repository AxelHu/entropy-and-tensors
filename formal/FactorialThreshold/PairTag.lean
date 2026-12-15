import FactorialThreshold.Blade

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {A B S J : Submodule K V} {L : Submodule K (Alt K V 2)}
  {F : Finset (Alt K V 2)} {f g : Alt K V 2} {d u m n a b : ℕ}


omit [FiniteDimensional K V] in
lemma factor_through (A : Submodule K V) (S : Submodule K V) (P : Submodule K S)
    (h : cut S A ≤ P) :
    ∃ z : V →ₗ[K] S ⧸ P, (∀ s : S, z s = P.mkQ s) ∧ A ≤ z.ker := by
  let t := A.mkQ.comp S.subtype
  have h₀ : t.ker ≤ P.mkQ.ker := by
    rw [Submodule.ker_mkQ,show t.ker = cut S A by
      rw [show t = A.mkQ.comp S.subtype from rfl,LinearMap.ker_comp,Submodule.ker_mkQ];rfl]
    exact h
  let j := t.ker.liftQ t le_rfl
  obtain ⟨p,hp⟩ := j.exists_leftInverse_of_injective (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let φ := t.ker.liftQ P.mkQ h₀
  refine ⟨φ.comp (p.comp A.mkQ),?_,?_⟩
  · intro s
    have hE : p (t s) = t.ker.mkQ s := DFunLike.congr_fun hp (t.ker.mkQ s)
    change φ (p (t s)) = _
    rw [hE]
    rfl
  intro x hx
  change φ (p (A.mkQ x)) = _
  rw [LinearMap.mem_ker.mp (show x ∈ A.mkQ.ker by rwa [Submodule.ker_mkQ]),map_zero,map_zero]

omit [FiniteDimensional K V] in
lemma read_restriction {P : Submodule K S} {p : Alt K S 2} (x : Alt K (S ⧸ P) 2)
    (hx : pull P.mkQ 2 x = p)
    (hf : restrict2 S f = p) (z : V →ₗ[K] S ⧸ P)
    (hz : ∀ s : S, z s = P.mkQ s) (hb : rad f ≤ z.ker)
    (hJ : J ≤ S ⊔ rad f) :
    restrict2 J f = pull (z.comp J.subtype) 2 x := by
  apply AlternatingMap.ext
  intro y
  have hy (i : Fin 2) : ∃ s : S, (y i : V) - s ∈ rad f := by
    obtain ⟨s,hs,a,ha,he⟩ := Submodule.mem_sup.mp (hJ (y i).property)
    exact ⟨⟨s,hs⟩,by change (y i : V) - s ∈ _; rw [←he,add_sub_cancel_left];exact ha⟩
  choose s hs using hy
  have hy1 (i : Fin 2) : (rad f).mkQ (y i) = (rad f).mkQ (s i) :=
    (Submodule.Quotient.eq _).mpr (hs i)
  have hy2 : z.comp J.subtype ∘ y = P.mkQ ∘ s := by
    funext i
    change z (y i) = P.mkQ (s i)
    rw [←hz,←sub_eq_zero,←map_sub]
    exact hb (hs i)
  change f (J.subtype ∘ y) = x (z.comp J.subtype ∘ y)
  rw [agree f (rad f).mkQ (by rw [Submodule.ker_mkQ];exact le_rfl)
    (J.subtype ∘ y) (S.subtype ∘ s) hy1,hy2]
  change restrict2 S f s = pull P.mkQ 2 x s
  rw [hf,hx]


end FactorialThreshold
end
