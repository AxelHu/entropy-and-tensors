import QuotientBaer.Ball
import QuotientBaer.Islands

/-! Linear equations modulo arbitrary ideals reduce to simultaneous
cosets, using the nilpotence of every nonunit. -/
namespace QuotientBaer
open LayerCriterion CountableCorner Submodule Cardinal
noncomputable section
universe u
variable {R : Type u} [CommRing R] {κ : Cardinal.{u}} {I J m : Ideal R}
    {U : Submodule R (R × R)} {a b e : R}


def ball (I : Ideal R) (x : R) : Ideal R :=
  Submodule.comap (LinearMap.toSpanSingleton R R x) I

lemma one_row {z : R × R} (l : Chain R) (c : Consistent I U) (u : z ∈ U) :
    ∃ t : R, z.2 - z.1*t ∈ I := by
  by_cases d : z.1 ∣ z.2
  · obtain ⟨a,h⟩ := d
    exact ⟨a,by rw [←h,sub_self];exact I.zero_mem⟩
  by_cases t : z.2 ∈ I
  · exact ⟨0,by rw [mul_zero,sub_zero];exact t⟩
  obtain ⟨r,h,n⟩ := l.cut d I t
  exact (n (c _ (U.smul_mem r u) h)).elim

lemma two_rows {x y : R × R} {r s : R} (c : Consistent I U) (a : x ∈ U)
    (b : y ∈ U) (ux : x.2-x.1*r ∈ I) (uy : y.2-y.1*s ∈ I) (v : x.1 ∣ y.1) :
    r-s ∈ ball I y.1 := by
  obtain ⟨t,ht⟩ := v
  have q : y.2 - t*x.2 ∈ I := c _ (U.sub_mem b (U.smul_mem t a)) (by
    change y.1 - t*x.1 ∈ I
    rw [ht,mul_comm t,sub_self];exact I.zero_mem)
  have h := I.sub_mem uy (I.add_mem q (I.mul_mem_left t ux))
  change (r-s)*y.1 ∈ I
  rw [ht] at h ⊢
  convert h using 1
  ring

lemma Chain.solve (l : Chain R) (h : Spherical R) : Solves R ℵ₀ := by
  intro I U k c
  obtain ⟨z,rfl⟩ := cg_size k
  have a (i) : z i ∈ span R (Set.range z) := subset_span (Set.mem_range_self i)
  choose r u using fun i => one_row l c (a i)
  let J (i) := ball I (z i).1
  have w (i j) (t : J i ≤ J j) : r i - r j ∈ J j := by
    rcases l.total (z i).1 (z j).1 with d|d
    · exact two_rows c (a i) (a j) (u i) (u j) d
    exact t (by rw [←neg_sub];exact (J i).neg_mem (two_rows c (a j) (a i) (u j) (u i) d))
  obtain ⟨t,v⟩ := h J r w
  refine ⟨t,?_⟩
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y g =>
    obtain ⟨i,rfl⟩ := g
    have q : (t-r i)*(z i).1 ∈ I := v i
    convert I.sub_mem (u i) q using 1
    ring
  | zero => simp
  | add y w _ _ f g =>
    rw [Prod.snd_add,Prod.fst_add,add_mul,add_sub_add_comm];exact I.add_mem f g
  | smul a y _ g =>
    rw [Prod.smul_snd,Prod.smul_fst,smul_eq_mul,smul_eq_mul,mul_assoc,←mul_sub]
    exact I.mul_mem_left _ g

theorem Chain.equivalence (l : Chain R) :
    AllSI R ℵ₀ ↔ Spherical R := by
  rw [criterion]
  exact ⟨fun h => l.sphere (fix_of_baer h.baer),l.solve⟩
end
end QuotientBaer
