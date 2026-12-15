import ExteriorSieve.Freedom

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι]

def frame (P : V →ₗ[K] (ι → W)) (i : ι) : V →ₗ[K] W :=
  (LinearMap.proj i).comp P

def Rel (P : V →ₗ[K] (ι → W)) (f : ι → Alt K W h) : Prop :=
  ∑ i, pull (frame P i) h (f i) = 0

omit [Fintype ι] in
lemma eval_sum (f : ι → Alt K V h) (x : Fin h → V) (t : Finset ι) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [sum_insert hi,sum_insert hi, AlternatingMap.add_apply,ih]

variable {P : V →ₗ[K] (ι → W)} {f : ι → Alt K W h}

lemma Rel.eval (r : Rel P f) (x : Fin h → V) :
    ∑ i, f i (fun j => P (x j) i) = 0 := by
  have he := congrArg (fun b : Alt K V h => b x) (show ∑ i, pull (frame P i) _ (f i) = 0 from r)
  dsimp only at he
  rw [eval_sum] at he
  exact he

def axis (P : V →ₗ[K] (ι → W)) (i : ι) : W →ₗ[K] ((ι → W) ⧸ P.range) :=
  P.range.mkQ.comp (LinearMap.single K (fun _ => W) i)

lemma Rel.axis_strip {f : ι → Alt K W (h+1)} (r : Rel P f) (i : ι)
    (sur : Surjective (frame P i)) : f i ∈ strip (axis P i).ker _ := by
  rw [in_strip]
  intro y hy
  obtain ⟨z,hz⟩ := (Submodule.Quotient.mk_eq_zero P.range).mp
    (show Submodule.Quotient.mk (Pi.single i y) = (0 : (ι → W) ⧸ P.range) from hy)
  apply AlternatingMap.ext
  intro a
  choose b hb using fun j => sur (a j)
  have eq : (fun j => P (Matrix.vecCons z b j) i) = Matrix.vecCons y a := by
    funext j;cases j using Fin.cases
    · simp [hz]
    · simpa using hb _
  have e := r.eval (Matrix.vecCons z b)
  rw [sum_eq_single i,eq] at e
  · exact e
  · intro l _ hl
    exact (f l).map_coord_zero 0 (by simp [hz, hl])
  · exact fun hn => (hn (mem_univ _)).elim

variable [FiniteDimensional K W]

omit [FiniteDimensional K W] in
lemma cod_ker (g : W →ₗ[K] V) : cod g.ker = finrank K g.range :=
  g.quotKerEquivRange.finrank_eq

lemma Rel.obstruction {f : ι → Alt K W (h+1)} (r : Rel P f) (i : ι)
    (sur : Surjective (frame P i)) (hn : f i ≠ 0) :
    h+1 ≤ finrank K (axis P i).range := by
  rw [←cod_ker]
  exact height (r.axis_strip i sur) hn

lemma Rel.defect {f : ι → Alt K W (h+1)} (r : Rel P f) (i : ι)
    (sur : Surjective (frame P i)) (hn : f i ≠ 0) :
    h+1 ≤ cod P.range :=
  (r.obstruction i sur hn).trans (Submodule.finrank_le _)

omit [Fintype ι] [FiniteDimensional K W] in
lemma reroute (i j : ι) (ne : j ≠ i) (hv : Surjective (axis P j)) (x : W) :
    ∃ z : V, P z i = x ∧ ∀ l, l ≠ i → l ≠ j → P z l = 0 := by
  obtain ⟨b,hb⟩ := hv (axis P i x)
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq P.range).mp
    (show Submodule.Quotient.mk (Pi.single i x) =
          Submodule.Quotient.mk (Pi.single j b) from hb.symm)
  exact ⟨z,by simp [hz, ne.symm], fun l li lj => by simp [hz, li, lj]⟩

/-- A circuit of three or more blocks costs at least one more independent
coincidence than the elementary bound from a single nonzero component. -/
lemma Rel.triple {f : ι → Alt K W (h+2)} (r : Rel P f)
    (i j k : ι) (ji : j ≠ i) (ki : k ≠ i) (kj : k ≠ j)
    (sur : ∀ l, Surjective (frame P l)) (hn : ∀ l, f l ≠ 0) :
    h+3 ≤ cod P.range := by
  by_contra! lt
  have onto (l : ι) : Surjective (axis P l) := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    apply le_antisymm (Submodule.finrank_le _)
    exact (show cod P.range ≤ h+2 by omega).trans (r.obstruction l (sur l) (hn l))
  apply hn i
  apply AlternatingMap.ext
  intro x
  obtain ⟨a,ha,hj⟩ := reroute i j ji (onto j) (x 0)
  obtain ⟨b,hb,hk⟩ := reroute i k ki (onto k) (x 1)
  choose c hc using fun l : Fin h => sur i (x l.succ.succ)
  let y := Matrix.vecCons a (Matrix.vecCons b c)
  have eq : (fun l => P (y l) i) = x := by
    funext l
    cases l using Fin.cases
    · exact ha
    case succ l =>
      cases l using Fin.cases
      · exact hb
      case succ l => exact hc l
  have e := r.eval y
  rw [sum_eq_single i,eq] at e
  · exact e
  · intro l _ li
    by_cases lj : l = j
    · exact (f l).map_coord_zero 1 (hk l li (lj ▸ kj.symm))
    · exact (f l).map_coord_zero 0 (hj l li lj)
  · exact fun hn' => (hn' (mem_univ _)).elim

end ExteriorSieve
end
