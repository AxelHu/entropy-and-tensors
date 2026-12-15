import BilinearBulk.Cut

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable {B C : Bi K V} {P : Submodule K V}

def full (B : Bi K V) (P : Submodule K V) :=
  ∀ x ∈ P, (∀ y ∈ P, B x y = 0) → x = 0

lemma compl_full (h : IsCompl (LinearMap.ker B) P) (ha : ZeroDiag B) :
    full B P := by
  intro x hx he
  have hu : B x = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨a,ha',b,hb,rfl⟩ := Submodule.mem_sup.mp
      (show y ∈ LinearMap.ker B ⊔ P by rw [h.sup_eq_top];trivial)
    rw [map_add,he b hb,skew ha,show B a = 0 from ha']
    simp
  exact disjoint_iff_inf_le.mp h.disjoint (show x ∈ LinearMap.ker B ⊓ P from ⟨hu,hx⟩)

lemma full.add (h : full B P) (hc : pull P.subtype C = 0) :
    full (B+C) P := by
  intro x hx he
  apply h x hx
  intro y hy
  have a : C x y = 0 :=
    DFunLike.congr_fun (DFunLike.congr_fun hc ⟨x,hx⟩) ⟨y,hy⟩
  have b : B x y + C x y = 0 := he y hy
  rwa [a,add_zero] at b

abbrev crossRead (P : Submodule K V) (C : Bi K V) : V →ₗ[K] Dual K P :=
  P.subtype.dualMap.comp C

lemma cross_vanish (ha : ZeroDiag C) (hc : crossRead P C = 0)
    (x : V) (hx : x ∈ P) : C x = 0 := by
  apply LinearMap.ext
  intro y
  have h : C y x = 0 := DFunLike.congr_fun (DFunLike.congr_fun hc y) ⟨x,hx⟩
  rw [skew ha,h,neg_zero]
  rfl

variable [FiniteDimensional K V]

lemma full.image (h : full B P) : finrank K (P.map B) = finrank K P := by
  have hz : P ⊓ LinearMap.ker B = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply h x hx.1
    intro y _
    rw [show B x = 0 from hx.2]; rfl
  have hh := FactorialThreshold.image_cost B P
  rwa [hz,finrank_bot,add_zero] at hh

lemma full.rank (h : full B P) : finrank K P ≤ rk B := by
  rw [← h.image]
  exact Submodule.finrank_mono (by rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩)

lemma full.exact (h : full B P) (hr : rk B = finrank K P) :
    P.map B = LinearMap.range B := by
  apply Submodule.eq_of_le_of_finrank_eq _ (h.image.trans hr.symm)
  rintro _ ⟨x,_,rfl⟩;exact ⟨x,rfl⟩

lemma squeeze (h : full B P) (hr : rk B = finrank K P) (ha : ZeroDiag C)
    (hb : rk (B+C) = finrank K P) (hc : crossRead P C = 0) : C = 0 := by
  have w : pull P.subtype C = 0 := by
    ext x y
    change C x.val y.val = 0
    rw [cross_vanish ha hc x x.2];rfl
  have e : P.map (B+C) ≤ P.map B := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,hx,by rw [LinearMap.add_apply,cross_vanish ha hc x hx,add_zero]⟩
  apply LinearMap.ext
  intro x
  have hs : C x ∈ P.map B := by
    have a := (h.add w).exact hb
    have j : (B+C) x ∈ P.map B := e (by rw [a];exact ⟨_,rfl⟩)
    have k : B x ∈ P.map B := by rw [h.exact hr];exact ⟨_,rfl⟩
    exact (Submodule.add_mem_iff_right _ k).mp j
  obtain ⟨y,hy,he⟩ := hs
  have hz : y = 0 := h y hy (by
    intro z hz
    rw [he,skew ha,cross_vanish ha hc z hz]
    simp)
  rw [← he,hz,map_zero]
  rfl

lemma half (ha : ZeroDiag C) (hz : pull P.subtype C = 0) :
    2*finrank K (LinearMap.range (crossRead P C)) ≤ rk C := by
  apply half_rank ha
  intro x hx
  rw [Submodule.mem_dualAnnihilator] at hx
  apply LinearMap.ext
  intro y
  apply hx y
  apply LinearMap.ext
  intro z
  exact DFunLike.congr_fun (DFunLike.congr_fun hz y) z


end BilinearBulk
end
