import CatalyticCodes.ClosedStar
import Mathlib.Data.Sym.Sym2

/-! # Global pairing coefficients and their star layout

Unordered pairs index the product without imposing any order on the
vertices. Nonedges, including the diagonal, contribute one. The connection
to the intrinsic star computation is independent of vertex ordering and
allows different finite alphabets at all sites.
-/

open scoped BigOperators
namespace CatalyticCodes.GraphCoefficients
open ClosedStar Sym2

variable {V : Type*} (G : SimpleGraph V) (A : V → Type*) [∀ v, Fintype (A v)]
variable (P : PairPhases G A)
variable (symm : ∀ j k x y, P.value j k x y = P.value k j y x)

abbrev Words := ∀ v, A v

def pairTerm (w : Words A) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun j k => P.value j k (w j) (w k), fun j k => symm j k _ _⟩

@[simp] lemma pairTerm_mk (w : Words A) (j k : V) :
    pairTerm G A P symm w s(j,k) = P.value j k (w j) (w k) := rfl

variable [Fintype V]

/-- Unnormalized amplitudes; their common positive scalar is immaterial
to local invertible equivalence and to all cut ranges. -/
noncomputable def graphPhase (w : Words A) : ℂ := open Classical in
  ∏ e : Sym2 V, pairTerm G A P symm w e

theorem graphPhase_unit (w : Words A) :
    graphPhase G A P symm w * star (graphPhase G A P symm w) = 1 := by
  classical
  unfold graphPhase
  rw [show star (∏ e, _) = _ from map_prod (starRingEnd ℂ) _ _]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _
  induction p using Sym2.inductionOn with
  | _ j k => exact P.unimodular j k (w j) (w k)

variable (i : V)

noncomputable def joinStar (a : A i) (x : NeighbourWords G A i)
    (z : ExteriorWords G A i) : Words A := open Classical in
  fun j => if h : j = i then h.symm ▸ a
    else if h' : G.Adj i j then x ⟨j,h'⟩ else z ⟨j,h,h'⟩

omit [∀ v, Fintype (A v)] [Fintype V] in
@[simp] theorem joinStar_self (a : A i) (x : NeighbourWords G A i)
    (z : ExteriorWords G A i) : joinStar G A i a x z i = a := by
  simp [joinStar]

omit [∀ v, Fintype (A v)] [Fintype V] in
@[simp] theorem joinStar_neighbour (a : A i) (x : NeighbourWords G A i)
    (z : ExteriorWords G A i) (j : G.neighborSet i) : joinStar G A i a x z j.val = x j := by
  have hj : G.Adj i j.val := j.property
  simp [joinStar, hj, (G.ne_of_adj hj).symm]

omit [∀ v, Fintype (A v)] [Fintype V] in
@[simp] theorem joinStar_exterior (a : A i) (x : NeighbourWords G A i)
    (z : ExteriorWords G A i) (j : Exterior G i) : joinStar G A i a x z j.val = z j := by
  simp [joinStar, j.property.1, j.property.2]

noncomputable def starCoordinates : Words A ≃ StarWords G A i × ExteriorWords G A i where
  toFun w := ⟨⟨w i, fun j => w j.val⟩, fun j => w j.val⟩
  invFun w := joinStar G A i w.1.1 w.1.2 w.2
  left_inv w := by
    classical
    funext j
    by_cases h : j = i
    · subst j; simp
    by_cases he : G.Adj i j <;> simp [joinStar,h,he]
  right_inv w := by
    rcases w with ⟨⟨a,x⟩,z⟩
    change ((joinStar G A i a x z i, fun (j : G.neighborSet i) => joinStar G A i a x z j.val),
      fun (j : Exterior G i) => joinStar G A i a x z j.val) = _
    simp

noncomputable def externalPhase [Fintype (Exterior G i)] (z : ExteriorWords G A i) : ℂ :=
  open Classical in ∏ e : Sym2 (Exterior G i),
    Sym2.lift (α := Exterior G i) (β := ℂ) ⟨fun (j k : Exterior G i) => P.value j.val k.val (z j) (z k),
      fun (j k : Exterior G i) => symm j.val k.val _ _⟩ e

omit [Fintype V] in
theorem externalPhase_unit [Fintype (Exterior G i)] (z : ExteriorWords G A i) :
    externalPhase G A P symm i z * star (externalPhase G A P symm i z) = 1 := by
  classical
  unfold externalPhase
  rw [show star (∏ e, _) = _ from map_prod (starRingEnd ℂ) _ _]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p _
  induction p using Sym2.inductionOn with
  | _ j k => exact P.unimodular j.val k.val (z j) (z k)

private abbrev StarPairs :=
  G.neighborSet i ⊕ (Sym2 (Exterior G i) ⊕ (Exterior G i × G.neighborSet i))

private def indexPair : StarPairs G i → Sym2 V
  | .inl j => s(j.val,i)
  | .inr (.inl e) => e.map Subtype.val
  | .inr (.inr (e,j)) => s(j.val,e.val)

omit [Fintype V] in
private theorem vertex_types (n : G.neighborSet i) (e : Exterior G i) :
    n.val ≠ i ∧ e.val ≠ i ∧ n.val ≠ e.val := by
  refine ⟨(G.ne_of_adj n.property).symm,e.property.1,?_⟩
  exact fun h => e.property.2 (h ▸ n.property)

omit [Fintype V] in
private theorem indexPair_inj : Function.Injective (indexPair G i) := by
  rintro (j|e|⟨a,j⟩) (k|f|⟨b,k⟩)
  · simp only [indexPair, Sym2.congr_left, Sum.inl.injEq]
    exact Subtype.ext
  · induction f using Sym2.inductionOn with
    | _ a b =>
      simp only [indexPair, Sym2.map_mk, Sym2.eq_iff]
      rintro (⟨_,h⟩|⟨_,h⟩)
      · exact (b.property.1 h.symm).elim
      · exact (a.property.1 h.symm).elim
  · simp only [indexPair, Sym2.eq_iff]
    rintro (⟨_,h⟩|⟨_,h⟩)
    · exact (b.property.1 h.symm).elim
    · exact ((vertex_types G i k b).1 h.symm).elim
  · intro h
    exfalso
    induction e using Sym2.inductionOn with
    | _ a b =>
      simp only [indexPair, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨_,h⟩|⟨h,_⟩
      · exact b.property.1 h
      · exact a.property.1 h
  · simp only [indexPair, Sum.inr.injEq, Sum.inl.injEq]
    exact fun h => Sym2.map.injective (f := (Subtype.val : Exterior G i → V)) Subtype.val_injective h
  · intro h
    exfalso
    induction e using Sym2.inductionOn with
    | _ c d =>
      simp only [indexPair, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h,_⟩|⟨_,h⟩
      · exact (vertex_types G i k c).2.2 h.symm
      · exact (vertex_types G i k d).2.2 h.symm
  · simp only [indexPair, Sym2.eq_iff]
    rintro (⟨_,h⟩|⟨h,_⟩)
    · exact (a.property.1 h).elim
    · exact ((vertex_types G i j a).1 h).elim
  · intro h
    exfalso
    induction f using Sym2.inductionOn with
    | _ c d =>
      simp only [indexPair, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h,_⟩|⟨h,_⟩
      · exact (vertex_types G i j c).2.2 h
      · exact (vertex_types G i j d).2.2 h
  · simp only [indexPair, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq]
    rintro (⟨hj,hk⟩|⟨hj,_⟩)
    · exact ⟨Subtype.ext hk,Subtype.ext hj⟩
    · exact ((vertex_types G i j b).2.2 hj).elim

omit [Fintype V] in
private theorem indexPair_covers (girth : 5 ≤ G.egirth) (j k : V) (h : G.Adj j k) :
    ∃ p, indexPair G i p = s(j,k) := by
  classical
  by_cases hj : j = i
  · subst j
    exact ⟨.inl ⟨k,h⟩, Sym2.eq_swap⟩
  by_cases hk : k = i
  · subst k
    exact ⟨.inl ⟨j,G.symm h⟩,rfl⟩
  by_cases hj' : G.Adj i j <;> by_cases hk' : G.Adj i k
  · exact (no_edges_between_neighbours G girth i ⟨j,hj'⟩ ⟨k,hk'⟩ h).elim
  · exact ⟨.inr (.inr (⟨k,hk,hk'⟩,⟨j,hj'⟩)),rfl⟩
  · exact ⟨.inr (.inr (⟨j,hj,hj'⟩,⟨k,hk'⟩)),Sym2.eq_swap⟩
  · exact ⟨.inr (.inl s((⟨j,hj,hj'⟩ : Exterior G i),⟨k,hk,hk'⟩)),rfl⟩

/-- The global unordered edge product is exactly its star coefficient
model, with the exterior-only phase instantiated by the remaining edges.
Only absence of triangles is used in the layout; the stronger girth
hypothesis is needed for the intrinsic axis itself. -/
theorem coefficient_at_star [Fintype (G.neighborSet i)] [Fintype (Exterior G i)]
    (girth : 5 ≤ G.egirth) (a : A i) (x : NeighbourWords G A i) (z : ExteriorWords G A i) :
    graphPhase G A P symm (joinStar G A i a x z) =
      coefficient G A i P (externalPhase G A P symm i) x a z := by
  classical
  let f := pairTerm G A P symm (joinStar G A i a x z)
  have hc : (∏ p : StarPairs G i, f (indexPair G i p)) = (∏ p : Sym2 V, f p) := by
    refine Finset.prod_bij_ne_one (fun p _ _ => indexPair G i p) (by simp)
      (fun _ _ _ _ _ _ h => indexPair_inj G i h) ?_ (by simp)
    intro p hp hn
    induction p using Sym2.inductionOn with
    | _ j k =>
      have hedge : G.Adj j k := by
        by_contra nh
        exact hn (P.off_edge nh _ _)
      obtain ⟨q,hq⟩ := indexPair_covers G i girth j k hedge
      exact ⟨q,Finset.mem_univ _,hq ▸ hn,hq⟩
  change (∏ p : Sym2 V, f p) = _
  rw [← hc, Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_prod_type]
  unfold coefficient middle externalPhase
  rw [mul_assoc]
  congr 1
  · apply Finset.prod_congr rfl
    intro j _
    simp [f,indexPair]
  · congr 1
    · apply Finset.prod_congr rfl
      intro e _
      induction e using Sym2.inductionOn with
      | _ j k => simp [f,indexPair]
    · apply Finset.prod_congr rfl
      intro e _
      apply Finset.prod_congr rfl
      intro j _
      simp [f,indexPair]

end CatalyticCodes.GraphCoefficients

#print axioms CatalyticCodes.GraphCoefficients.coefficient_at_star
