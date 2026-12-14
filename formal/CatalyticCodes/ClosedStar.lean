import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Girth
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Tactic.NormNum

/-! # Closed-star partial traces for pairing-state amplitudes

The key graph input is a distinct, private exterior neighbour for each
neighbour of the chosen centre. In the finite phase-sum model, these labels
eliminate every off-diagonal entry on the whole tuple of neighbour labels.
-/

open scoped BigOperators

namespace CatalyticCodes.ClosedStar

variable {V : Type*} (G : SimpleGraph V)

abbrev Exterior (i : V) := {e : V // e ≠ i ∧ ¬ G.Adj i e}

private theorem forbid_triangle (girth : 5 ≤ G.egirth)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons ca .nil))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, SimpleGraph.Walk.isPath_def, bc.ne, ca.ne, ab.ne.symm]
  have hi : (5 : ℕ∞) ≤ (3 : ℕ∞) :=
    girth.trans (by simpa [w] using SimpleGraph.egirth_le_length hw)
  norm_num at hi

private theorem forbid_square (girth : 5 ≤ G.egirth)
    {a b c d : V} (ab : G.Adj a b) (bc : G.Adj b c)
    (cd : G.Adj c d) (da : G.Adj d a) (ac : a ≠ c) (bd : b ≠ d) : False := by
  let w : G.Walk a a := .cons ab (.cons bc (.cons cd (.cons da .nil)))
  have hw : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    simp [w, SimpleGraph.Walk.isPath_def, bc.ne, cd.ne, da.ne, bd, ab.ne.symm, ac.symm]
  have hi : (5 : ℕ∞) ≤ (4 : ℕ∞) :=
    girth.trans (by simpa [w] using SimpleGraph.egirth_le_length hw)
  norm_num at hi

/-- Adjacent vertices of a closed star cannot both be neighbours of the
centre. This removes all neighbour-to-neighbour phase factors. -/
theorem no_edges_between_neighbours (girth : 5 ≤ G.egirth) (i : V)
    (j k : G.neighborSet i) : ¬ G.Adj j.val k.val :=
  fun h => forbid_triangle G girth j.property h (G.symm k.property)

theorem private_neighbour_exists [∀ i, Fintype (G.neighborSet i)]
    (girth : 5 ≤ G.egirth) (degree : ∀ i, 2 ≤ G.degree i)
    (i : V) (j : G.neighborSet i) :
    ∃ e : Exterior G i, G.Adj j.val e.val ∧
      ∀ k : G.neighborSet i, G.Adj k.val e.val → k = j := by
  have ji : G.Adj j.val i := G.symm j.property
  have hex : ∃ e, G.Adj j.val e ∧ e ≠ i := by
    by_contra! h
    have h₁ : G.degree j.val = 1 :=
      SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr ⟨i, ji, fun x hx => h x hx⟩
    have := degree j.val
    omega
  obtain ⟨e, hje, hei⟩ := hex
  have hie : ¬ G.Adj i e := fun h => forbid_triangle G girth j.property hje (G.symm h)
  refine ⟨⟨e, hei, hie⟩, hje, ?_⟩
  intro k hke
  by_contra hkj
  exact forbid_square G girth j.property hje (G.symm hke) (G.symm k.property) hei.symm
    (fun hk => hkj (Subtype.ext hk.symm))

/-- Private exterior labels for distinct neighbours can be chosen distinctly;
in fact every possible choice of private neighbours is injective. -/
theorem private_neighbours [∀ i, Fintype (G.neighborSet i)]
    (girth : 5 ≤ G.egirth) (degree : ∀ i, 2 ≤ G.degree i)
    (i : V) :
    ∃ e : G.neighborSet i → Exterior G i,
      Function.Injective e ∧
      ∀ j k : G.neighborSet i, G.Adj k.val (e j).val ↔ k = j := by
  classical
  choose e he using private_neighbour_exists G girth degree i
  refine ⟨e, ?_, ?_⟩
  · intro j k h
    apply (he k).2 j
    rw [← h]
    exact (he j).1
  · intro j k
    exact ⟨(he j).2 k, fun h => h ▸ (he j).1⟩

section Trace

variable (A : V → Type*) (i : V)
variable [Fintype (G.neighborSet i)] [Fintype (Exterior G i)] [∀ v, Fintype (A v)]

abbrev NeighbourWords := (j : G.neighborSet i) → A j.val
abbrev ExteriorWords := (e : Exterior G i) → A e.val

/-- An undirected pair phase written in a fixed orientation at each summation.
Only its value one off-edge, norm-one values, and exact orthogonality are
needed in this trace calculation. -/
structure PairPhases where
  value : ∀ j e : V, A j → A e → ℂ
  off_edge : ∀ {j e}, ¬ G.Adj j e → ∀ x z, value j e x z = 1
  unimodular : ∀ j e x z, value j e x z * star (value j e x z) = 1
  orthogonal : ∀ {j e}, G.Adj j e → ∀ {x y : A j}, x ≠ y →
    (∑ z : A e, value j e x z * star (value j e y z)) = 0

/-- Perfect additive edge bicharacters provide precisely the phases
required by the closed-star trace lemma. Non-edges have phase one. -/
noncomputable def PairPhases.ofBicharacters [∀ v, AddCommGroup (A v)]
    (B : ∀ j e : V, G.Adj j e → A j →+ AddChar (A e) ℂ)
    (hinj : ∀ j e (h : G.Adj j e), Function.Injective (B j e h)) :
    PairPhases G A := open Classical in
  { value := fun j e x z => if h : G.Adj j e then B j e h x z else 1
    off_edge := by intros; simp [*]
    unimodular := by
      intro j e x z
      by_cases h : G.Adj j e
      · simp only [dif_pos h]
        change (B j e h x) z * starRingEnd ℂ ((B j e h x) z) = 1
        rw [← AddChar.inv_apply_eq_conj]
        exact mul_inv_cancel₀ ((AddChar.val_isUnit _ _).ne_zero)
      · simp [h]
    orthogonal := by
      intro j e h x y hx
      simp only [dif_pos h]
      let ψ := B j e h x - B j e h y
      have hB : ψ ≠ 0 := sub_ne_zero.mpr (fun he => hx (hinj j e h he))
      have hf (z : A e) : ψ z = (B j e h x) z * star ((B j e h y) z) := by
        change (B j e h x - B j e h y) z = (B j e h x) z * starRingEnd ℂ ((B j e h y) z)
        rw [AddChar.sub_apply, AddChar.map_neg_eq_conj]
      simp_rw [← hf]
      simpa only [hB, if_false] using ψ.sum_eq_ite }

variable (P : PairPhases G A)

noncomputable def middle (x : NeighbourWords G A i) (a : A i) : ℂ :=
  ∏ j : G.neighborSet i, P.value j.val i (x j) a

noncomputable def outsideFactor (x y : NeighbourWords G A i)
    (e : Exterior G i) (z : A e.val) : ℂ :=
  ∏ j : G.neighborSet i, P.value j.val e.val (x j) z * star (P.value j.val e.val (y j) z)

noncomputable def coefficient (externalPhase : ExteriorWords G A i → ℂ)
    (x : NeighbourWords G A i) (a : A i) (z : ExteriorWords G A i) : ℂ :=
  middle G A i P x a * externalPhase z *
    ∏ e : Exterior G i, ∏ j : G.neighborSet i, P.value j.val e.val (x j) (z e)

noncomputable def reducedEntry (externalPhase : ExteriorWords G A i → ℂ)
    (x y : NeighbourWords G A i) (a b : A i) : ℂ := open Classical in
  ∑ z : ExteriorWords G A i,
    coefficient G A i P externalPhase x a z * star (coefficient G A i P externalPhase y b z)

private theorem star_prod' {J : Type*} (s : Finset J) (f : J → ℂ) :
    star (∏ j ∈ s, f j) = ∏ j ∈ s, star (f j) :=
  map_prod (starRingEnd ℂ) f s

private theorem full_product [Fintype (ExteriorWords G A i)] (x y : NeighbourWords G A i)
    (externalPhase : ExteriorWords G A i → ℂ)
    (h : ∀ z, externalPhase z * star (externalPhase z) = 1) (a b : A i) :
    (∑ z : ExteriorWords G A i,
        coefficient G A i P externalPhase x a z * star (coefficient G A i P externalPhase y b z)) =
      (middle G A i P x a * star (middle G A i P y b)) *
        ∑ z : ExteriorWords G A i, ∏ e, outsideFactor G A i P x y e (z e) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  unfold coefficient outsideFactor
  simp only [star_mul, star_prod', Finset.prod_mul_distrib]
  calc
    _ = (middle G A i P x a * star (middle G A i P y b)) *
        (externalPhase z * star (externalPhase z)) *
        ((∏ e : Exterior G i, ∏ j : G.neighborSet i, P.value j.val e.val (x j) (z e)) *
        (∏ e : Exterior G i, ∏ j : G.neighborSet i, star (P.value j.val e.val (y j) (z e)))) :=
          by ac_rfl
    _ = _ := by rw [h z, mul_one]

omit [Fintype (G.neighborSet i)] in
/-- The full closed-star partial trace in phase-product coordinates. The
factor outside the star (all edges wholly outside) may be any unit-modulus
function: it cancels. Distinct neighbour tuples have zero matrix entries;
on any one neighbour tuple the central block is the outer product
of its phase character. -/
theorem reducedEntry_formula
    [∀ v, Fintype (G.neighborSet v)]
    (girth : 5 ≤ G.egirth) (degree : ∀ v, 2 ≤ G.degree v)
    (externalPhase : ExteriorWords G A i → ℂ)
    (hphase : ∀ z, externalPhase z * star (externalPhase z) = 1)
    (x y : NeighbourWords G A i) (a b : A i) :
    reducedEntry G A i P externalPhase x y a b =
      open Classical in
        if x = y then
          (middle G A i P x a * star (middle G A i P x b)) *
            (∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ))
        else 0 := by
  classical
  unfold reducedEntry
  rw [full_product G A i P x y externalPhase hphase, ← Fintype.prod_sum]
  by_cases hxy : x = y
  · subst y
    simp only [if_true, outsideFactor, P.unimodular, Finset.prod_const_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
  · have hx : ∃ j, x j ≠ y j := by
      by_contra! h
      exact hxy (funext h)
    obtain ⟨j, hj⟩ := hx
    obtain ⟨e, he, hp⟩ := private_neighbour_exists G girth degree i j
    have hzero : (∑ z : A e.val, outsideFactor G A i P x y e z) = 0 := by
      have hout (z : A e.val) :
          outsideFactor G A i P x y e z =
            P.value j.val e.val (x j) z * star (P.value j.val e.val (y j) z) := by
        unfold outsideFactor
        apply Finset.prod_eq_single j
        · intro k _ hkj
          have hn : ¬ G.Adj k.val e.val := fun h => hkj (hp k h)
          simp [P.off_edge hn]
        · simp
      simp_rw [hout]
      exact P.orthogonal he hj
    have hpzero :
        (∏ e' : Exterior G i, ∑ z : A e'.val, outsideFactor G A i P x y e' z) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) hzero
    simp [hxy, hpzero]

end Trace

section Axis

variable (A : V → Type*) (i : V)
variable [Fintype (G.neighborSet i)] [∀ v, Fintype (A v)]
variable (P : PairPhases G A)

private theorem middle_unit (x : NeighbourWords G A i) (a : A i) :
    middle G A i P x a * star (middle G A i P x a) = 1 := by
  simp only [middle, star_prod', ← Finset.prod_mul_distrib, P.unimodular, Finset.prod_const_one]

private theorem middle_ortho_if_one_change (x y : NeighbourWords G A i)
    (j : G.neighborSet i) (hne : x j ≠ y j)
    (heq : ∀ k, k ≠ j → x k = y k) :
    (∑ a : A i, middle G A i P x a * star (middle G A i P y a)) = 0 := by
  have hp (a : A i) :
      middle G A i P x a * star (middle G A i P y a) =
        P.value j.val i (x j) a * star (P.value j.val i (y j) a) := by
    simp only [middle, star_prod', ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_single j
    · intro k _ h
      simp only [heq k h, P.unimodular]
    · simp
  simp_rw [hp]
  exact P.orthogonal (G.symm j.property) hne

abbrev StarWords := A i × NeighbourWords G A i

noncomputable def sliceVector (g : NeighbourWords G A i → ℂ)
    (z : StarWords G A i) : ℂ :=
  middle G A i P z.2 z.1 * g z.2

noncomputable def actAt (j : G.neighborSet i) (M : A j.val → A j.val → ℂ)
    (f : StarWords G A i → ℂ) (z : StarWords G A i) : ℂ := open Classical in
  ∑ t : A j.val, M (z.2 j) t * f (z.1, Function.update z.2 j t)

def Preserves (j : G.neighborSet i) (M : A j.val → A j.val → ℂ) : Prop :=
  ∀ g, ∃ h, ∀ z, actAt G A i j M (sliceVector G A i P g) z = sliceVector G A i P h z

/-- Intrinsic computational axis: a one-site operator at a neighbour
preserves the closed-star slice space precisely if it is diagonal.
This result is independent of the choice of coefficient character phases
and requires only the perfectly orthogonal columns of the pairings. -/
theorem preserves_iff_diagonal [Nonempty (A i)]
    (j : G.neighborSet i) (M : A j.val → A j.val → ℂ)
    (alphabet_nonempty : ∀ k : G.neighborSet i, Nonempty (A k.val)) :
    Preserves G A i P j M ↔ ∀ t u, t ≠ u → M t u = 0 := by
  classical
  constructor
  · intro h t u htu
    let x₀ : NeighbourWords G A i := fun k => Classical.choice (alphabet_nonempty k)
    let x := Function.update x₀ j t
    let y := Function.update x j u
    let g : NeighbourWords G A i → ℂ := fun w => if w = y then 1 else 0
    obtain ⟨h', hh'⟩ := h g
    have hxt : x j = t := by simp [x]
    have hyu : y j = u := by simp [y]
    have hxe (a : A i) : M t u * middle G A i P y a = middle G A i P x a * h' x := by
      have hz := hh' (a, x)
      unfold actAt sliceVector at hz
      rw [Finset.sum_eq_single u] at hz
      · simpa [hxt, y, g] using hz
      · intro v _ hv
        have hne : Function.update x j v ≠ y := fun he => hv (by simpa [hyu] using congrFun he j)
        simp [g, hne]
      · simp
    have hyx : ∀ k, k ≠ j → x k = y k := by
      intro k hkj
      exact (Function.update_of_ne hkj u x).symm
    have hadd := middle_ortho_if_one_change G A i P x y j
      (by simpa [hxt, hyu] using htu) hyx
    have hs := Finset.sum_congr (s₁ := (Finset.univ : Finset (A i))) rfl
      (fun a _ => congrArg (fun z : ℂ => z * star (middle G A i P y a)) (hxe a))
    simp only [mul_assoc, middle_unit, mul_one] at hs
    have hra : (∑ a : A i, middle G A i P x a * (h' x * star (middle G A i P y a))) =
        h' x * (∑ a : A i, middle G A i P x a * star (middle G A i P y a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro _ _
      ac_rfl
    rw [hra, hadd, mul_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    exact (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · intro h g
    refine ⟨fun x => M (x j) (x j) * g x, fun ⟨a, x⟩ => ?_⟩
    unfold actAt sliceVector
    rw [Finset.sum_eq_single (x j)]
    · simp [Function.update_eq_self, mul_left_comm]
    · intro u _ hu
      simp [h _ _ (Ne.symm hu)]
    · simp

end Axis

section Range

variable (A : V → Type*) (i : V)
variable [∀ v, Fintype (G.neighborSet v)] [Fintype (Exterior G i)] [∀ v, Fintype (A v)]
variable (P : PairPhases G A)

noncomputable def traceAction (ext : ExteriorWords G A i → ℂ)
    (f : StarWords G A i → ℂ) (z : StarWords G A i) : ℂ := open Classical in
  ∑ b : A i, ∑ y : NeighbourWords G A i,
    reducedEntry G A i P ext z.2 y z.1 b * f (b,y)

private theorem traceAction_factor (girth : 5 ≤ G.egirth) (degree : ∀ v, 2 ≤ G.degree v)
    (ext : ExteriorWords G A i → ℂ) (hphase : ∀ z, ext z * star (ext z) = 1)
    (f : StarWords G A i → ℂ) (a : A i) (x : NeighbourWords G A i) :
    traceAction G A i P ext f (a,x) =
      middle G A i P x a *
      ((∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ)) *
        (∑ b : A i, star (middle G A i P x b) * f (b,x))) := by
  classical
  unfold traceAction
  simp_rw [reducedEntry_formula G A i P girth degree ext hphase]
  simp only [ite_mul, zero_mul]
  have hx (b : A i) :
      (∑ y : NeighbourWords G A i,
        if x = y then
          (middle G A i P x a * star (middle G A i P x b)) *
            (∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ)) * f (b,y) else 0) =
      middle G A i P x a * (∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ)) *
        (star (middle G A i P x b) * f (b,x)) := by
    rw [Finset.sum_eq_single x]
    · simp only [if_true]
      ac_rfl
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  simp_rw [hx, Finset.mul_sum, mul_assoc]

/-- The reduced matrix has exactly the slice range used by the intrinsic
axis lemma, not merely a containment in that range. -/
theorem traceAction_range [∀ v, Nonempty (A v)]
    (girth : 5 ≤ G.egirth) (degree : ∀ v, 2 ≤ G.degree v)
    (ext : ExteriorWords G A i → ℂ) (hphase : ∀ z, ext z * star (ext z) = 1) :
    Set.range (traceAction G A i P ext) = Set.range (sliceVector G A i P) := by
  classical
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨fun x => (∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ)) *
        (∑ b : A i, star (middle G A i P x b) * f (b,x)),
      funext (fun ⟨a,x⟩ => (traceAction_factor G A i P girth degree ext hphase f a x).symm)⟩
  · rintro ⟨g, rfl⟩
    let C : ℂ := ∏ e : Exterior G i, (Fintype.card (A e.val) : ℂ)
    have hC : C ≠ 0 := Finset.prod_ne_zero_iff.mpr
      (fun e _ => Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := A e.val)))
    let a₀ : A i := Classical.choice inferInstance
    let f : StarWords G A i → ℂ := fun z =>
      if z.1 = a₀ then middle G A i P z.2 a₀ * (g z.2 / C) else 0
    refine ⟨f, funext (fun ⟨a,x⟩ => ?_)⟩
    rw [traceAction_factor G A i P girth degree ext hphase]
    change middle G A i P x a * (C * ∑ b : A i, star (middle G A i P x b) * f (b,x)) =
      middle G A i P x a * g x
    rw [Finset.sum_eq_single a₀]
    · simp only [f, if_true]
      calc
        _ = middle G A i P x a * ((C * (g x / C)) *
            (middle G A i P x a₀ * star (middle G A i P x a₀))) := by ac_rfl
        _ = _ := by rw [mul_div_cancel₀ _ hC, middle_unit, mul_one]
    · intro b _ hb
      simp [f, hb]
    · simp

/-- A coefficient-array flattening, acting on its exterior leg. -/
noncomputable def flatAction (ext : ExteriorWords G A i → ℂ)
    (f : ExteriorWords G A i → ℂ) (z : StarWords G A i) : ℂ := open Classical in
  ∑ w : ExteriorWords G A i, coefficient G A i P ext z.2 z.1 w * f w

private theorem traceAction_factors_through_flat (ext : ExteriorWords G A i → ℂ)
    (f : StarWords G A i → ℂ) :
    ∃ q, traceAction G A i P ext f = flatAction G A i P ext q := by
  classical
  refine ⟨fun w => ∑ b : A i, ∑ y : NeighbourWords G A i,
    star (coefficient G A i P ext y b w) * f (b,y), funext (fun ⟨a,x⟩ => ?_)⟩
  unfold traceAction flatAction reducedEntry
  simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  let C (b : A i) (y : NeighbourWords G A i) (w : ExteriorWords G A i) :=
    coefficient G A i P ext x a w * (star (coefficient G A i P ext y b w) * f (b, y))
  change (∑ b, ∑ y, ∑ w, C b y w) = (∑ w, ∑ b, ∑ y, C b y w)
  calc
    _ = ∑ b, ∑ w, ∑ y, C b y w := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

/-- The flattening itself has the exact slice range. This version does not
invoke positivity and is the one used under arbitrary local invertibles. -/
theorem flatAction_range [∀ v, Nonempty (A v)]
    (girth : 5 ≤ G.egirth) (degree : ∀ v, 2 ≤ G.degree v)
    (ext : ExteriorWords G A i → ℂ) (hphase : ∀ z, ext z * star (ext z) = 1) :
    Set.range (flatAction G A i P ext) = Set.range (sliceVector G A i P) := by
  classical
  ext w
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun x => ∑ z : ExteriorWords G A i,
      ext z * (∏ e : Exterior G i, ∏ j : G.neighborSet i, P.value j.val e.val (x j) (z e)) * f z,
      funext (fun ⟨a,x⟩ => ?_)⟩
    simp [sliceVector, flatAction, coefficient, Finset.mul_sum, mul_assoc]
  · intro hw
    rw [← traceAction_range G A i P girth degree ext hphase] at hw
    obtain ⟨f, rfl⟩ := hw
    obtain ⟨q, hq⟩ := traceAction_factors_through_flat G A i P ext f
    exact ⟨q, hq.symm⟩

/-- The computational axis, now stated directly for the flattening range. -/
theorem intrinsic_neighbour [∀ v, Nonempty (A v)]
    (girth : 5 ≤ G.egirth) (degree : ∀ v, 2 ≤ G.degree v)
    (ext : ExteriorWords G A i → ℂ) (hphase : ∀ z, ext z * star (ext z) = 1)
    (j : G.neighborSet i) (M : A j.val → A j.val → ℂ) :
    (∀ f ∈ Set.range (flatAction G A i P ext),
      actAt G A i j M f ∈ Set.range (flatAction G A i P ext)) ↔
      ∀ t u, t ≠ u → M t u = 0 := by
  rw [flatAction_range G A i P girth degree ext hphase]
  rw [← preserves_iff_diagonal G A i P j M (fun _ => inferInstance)]
  constructor
  · intro h g
    obtain ⟨k,hk⟩ := h (sliceVector G A i P g) ⟨g,rfl⟩
    exact ⟨k, fun z => (congrFun hk z).symm⟩
  · rintro h f ⟨g,rfl⟩
    obtain ⟨k,hk⟩ := h g
    exact ⟨k, (funext hk).symm⟩

end Range

section Center

variable (A : V → Type*) (i : V)
variable [Fintype (G.neighborSet i)] [∀ v, Fintype (A v)] [∀ v, AddCommGroup (A v)]
variable (B : ∀ j e : V, G.Adj j e → A j →+ AddChar (A e) ℂ)
variable (hinj : ∀ j e (h : G.Adj j e), Function.Injective (B j e h))

open Classical in
noncomputable def centralChar (x : NeighbourWords G A i) : AddChar (A i) ℂ :=
  ∏ j : G.neighborSet i, B j.val i (G.symm j.property) (x j)

theorem middle_eq_char (x : NeighbourWords G A i) (a : A i) :
    middle G A i (PairPhases.ofBicharacters G A B hinj) x a = centralChar G A i B x a := by
  simp only [centralChar, AddChar.prod_apply, middle, PairPhases.ofBicharacters]
  apply Finset.prod_congr rfl
  intro j _
  simp only [dif_pos (G.symm j.property)]

omit [∀ v, Fintype (A v)] in
theorem all_central_chars
    (j : G.neighborSet i) (h : Function.Surjective (B j.val i (G.symm j.property))) :
    Function.Surjective (centralChar G A i B) := by
  classical
  intro χ
  obtain ⟨x, rfl⟩ := h χ
  refine ⟨Function.update (fun _ => 0) j x, ?_⟩
  unfold centralChar
  rw [Finset.prod_eq_single j]
  · simp
  · intro k _ hkj
    rw [Function.update_of_ne hkj, map_zero]
    rfl
  · simp

/-- The projection space is invariant under centre operators exactly when
they are diagonal in the complete Fourier-character basis. Surjectivity
on just one edge suffices to include all the centre characters. -/
theorem central_axis
    (j : G.neighborSet i) (hsurj : Function.Surjective (B j.val i (G.symm j.property)))
    (M : A i → A i → ℂ) :
    (∀ g : NeighbourWords G A i → ℂ, ∃ h : NeighbourWords G A i → ℂ, ∀ a x,
      (∑ b : A i, M a b * sliceVector G A i (PairPhases.ofBicharacters G A B hinj) g (b,x)) =
        sliceVector G A i (PairPhases.ofBicharacters G A B hinj) h (a,x)) ↔
    (∀ χ : AddChar (A i) ℂ, ∃ c : ℂ, ∀ a : A i, (∑ b : A i, M a b * χ b) = χ a * c) := by
  classical
  simp only [sliceVector, middle_eq_char]
  constructor
  · intro h χ
    obtain ⟨x, rfl⟩ := all_central_chars G A i B j hsurj χ
    obtain ⟨k,hk⟩ := h (fun _ => 1)
    exact ⟨k x, fun a => by simpa using hk a x⟩
  · intro h g
    choose c hc using h
    refine ⟨fun x => c (centralChar G A i B x) * g x, fun a x => ?_⟩
    rw [← mul_assoc, ← hc (centralChar G A i B x) a, Finset.sum_mul]
    simp only [mul_assoc]

end Center

end CatalyticCodes.ClosedStar

#print axioms CatalyticCodes.ClosedStar.reducedEntry_formula
#print axioms CatalyticCodes.ClosedStar.preserves_iff_diagonal
#print axioms CatalyticCodes.ClosedStar.traceAction_range
#print axioms CatalyticCodes.ClosedStar.intrinsic_neighbour
#print axioms CatalyticCodes.ClosedStar.central_axis
