import CatalyticCodes.GraphRigidity

/-! # The scalar and local Pauli freedom in graph rigidity -/

open scoped BigOperators
namespace CatalyticCodes.GraphWeights

open ClosedStar GraphCoefficients GraphIsometry GraphRigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable [∀ i, Fintype (G.neighborSet i)]
variable {A B : V → Type*} [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]
variable [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]

noncomputable def centreCharacter (S : System G A) (w : Words A) (i : V) : AddChar (A i) ℂ :=
  centralChar G A i (fun j k h => (S.edge j k h).toAddMonoidHom) (fun j => w j.val)

omit [DecidableEq V] [∀ i, Fintype (G.neighborSet i)] in
theorem amplitude_zero (S : System G A) : S.amplitude (0 : Words A) = 1 := by
  classical
  unfold System.amplitude graphPhase
  apply Finset.prod_eq_one
  intro p _
  induction p using Sym2.inductionOn with
  | _ i j =>
    simp only [pairTerm_mk]
    by_cases h : G.Adj i j
    · rw [S.phases_edge h]
      simp
    · exact S.phases.off_edge h _ _

omit [Fintype V] [∀ i, Fintype (G.neighborSet i)] [∀ i, Fintype (A i)]
  [∀ i, AddCommGroup (A i)] in
private lemma joinStar_update (w : Words A) (i : V) (a : A i) :
    joinStar G A i a (fun j => w j.val) (fun j => w j.val) = Function.update w i a := by
  classical
  funext j
  by_cases hj : j = i
  · subst j; simp
  by_cases h : G.Adj i j <;> simp [joinStar,hj,h]

/-- Changing one vertex of the global graph state multiplies its
coefficient by the character carried by that vertex's neighbours. -/
theorem amplitude_update (S : System G A) (girth : 5 ≤ G.egirth)
    (w : Words A) (i : V) (a : A i) :
    S.amplitude (Function.update w i (w i + a)) =
      centreCharacter S w i a * S.amplitude w := by
  classical
  let x : NeighbourWords G A i := fun j => w j.val
  let z : ExteriorWords G A i := fun j => w j.val
  have hw : joinStar G A i (w i) x z = w := by
    rw [joinStar_update (G := G) w i, Function.update_eq_self]
  have hu : joinStar G A i (w i+a) x z = Function.update w i (w i+a) :=
    joinStar_update (G := G) w i (w i+a)
  have hm (t : A i) : middle G A i S.phases x t = centreCharacter S w i t :=
    middle_eq_char G A i _ _ x t
  calc
    _ = centreCharacter S w i a * S.amplitude (joinStar G A i (w i) x z) := by
      rw [← hu]
      simp only [System.amplitude, coefficient_at_star G A S.phases S.phases_symm i girth,
        coefficient, hm, AddChar.map_add_eq_mul]
      ac_rfl
    _ = _ := by rw [hw]

theorem amplitude_single (S : System G A) (girth : 5 ≤ G.egirth) (i : V) (a : A i) :
    S.amplitude (Function.update (0 : Words A) i a) = 1 := by
  have h := amplitude_update S girth (0 : Words A) i a
  simpa [centreCharacter,centralChar,amplitude_zero] using h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [∀ i, Fintype (A i)] in
private theorem centreCharacter_add (S : System G A) (w u : Words A) (i : V) (a : A i) :
    centreCharacter S (w+u) i a = centreCharacter S w i a * centreCharacter S u i a := by
  classical
  simp only [centreCharacter, centralChar, Pi.add_apply, AddEquiv.coe_toAddMonoidHom,
    map_add, AddChar.prod_apply, AddChar.add_apply, Finset.prod_mul_distrib]

/-- A global vertex translation consists of one scalar and one
single-site character at every vertex. -/
theorem amplitude_translate (S : System G A) (girth : 5 ≤ G.egirth) (w u : Words A) :
    S.amplitude (w+u) = S.amplitude w * S.amplitude u *
      ∏ i, centreCharacter S w i (u i) := by
  classical
  let u' (s : Finset V) (i : V) : A i := if i ∈ s then u i else 0
  have step (s : Finset V) :
      S.amplitude (w+u' s) = S.amplitude w * S.amplitude (u' s) *
        ∏ i ∈ s, centreCharacter S w i (u i) := by
    induction s using Finset.induction_on with
    | empty =>
      have hh : u' ∅ = (0 : Words A) := by funext i; simp [u']
      rw [hh,add_zero,amplitude_zero,mul_one,Finset.prod_empty,mul_one]
    | @insert i s hi ih =>
      have hu : u' (insert i s) = Function.update (u' s) i (u' s i + u i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [u',hi]
        · simp [u',h]
      have hw : w + u' (insert i s) =
          Function.update (w + u' s) i ((w + u' s) i + u i) := by
        funext j
        by_cases h : j = i
        · subst j; simp [u',hi]
        · simp [u',h]
      nth_rw 1 [hw]
      rw [amplitude_update S girth, centreCharacter_add, ih, hu, amplitude_update S girth,
        Finset.prod_insert hi]
      ac_rfl
  have h : u' Finset.univ = u := by funext i; simp [u']
  simpa only [h] using step Finset.univ

variable (S : System G A) (T : System G B)

/-- Once the centered label permutations are known, each nonzero local
multiplier is its value at zero times a local additive character. This
eliminates the possibility of additional diagonal gauge freedom. -/
theorem recover_weights (girth : 5 ≤ G.egirth)
    (f : ∀ i, A i ≃ B i) (e : ∀ i, A i ≃+ B i)
    (he : ∀ i a, e i a = f i a - f i 0)
    (κ : ∀ i, A i → ℂ) (hn : ∀ i a, κ i a ≠ 0)
    (hm : ∀ w : Words A, T.amplitude (fun i => f i (w i)) =
      (∏ i, κ i (w i)) * S.amplitude w) :
    ∃ χ : ∀ i, AddChar (A i) ℂ, ∀ i a, κ i a = κ i 0 * χ i a := by
  classical
  let w : Words B := fun i => f i 0
  let χ (i : V) := (centreCharacter T w i).compAddMonoidHom (e i).toAddMonoidHom
  refine ⟨χ,fun i a => ?_⟩
  let v := Function.update (0 : Words A) i a
  have hv : (fun j => f j (v j)) = Function.update w i (w i + e i a) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [v,w,he,add_sub_cancel]
    · simp [v,w, Function.update_of_ne h]
  have p (u : Words A) : (∏ j,κ j (u j)) =
      κ i (u i) * ∏ j ∈ (Finset.univ : Finset V).erase i, κ j (u j) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  let c : ℂ := ∏ j ∈ (Finset.univ : Finset V).erase i, κ j 0
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hn j 0)
  have hvprod : (∏ j, κ j (v j)) = κ i a * c := by
    rw [p]
    congr 1
    · simp [v]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [show v j = 0 from by simp [v, Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  have hw0 : T.amplitude w = κ i 0 * c := by
    calc
      T.amplitude w = (∏ j, κ j ((0 : Words A) j)) * S.amplitude 0 := hm 0
      _ = κ i 0 * c := by rw [p,amplitude_zero,mul_one]; rfl
  have hh := hm v
  rw [hv, amplitude_update T girth, hw0, hvprod, amplitude_single S girth, mul_one] at hh
  apply mul_right_cancel₀ hc
  change κ i a * c = (κ i 0 * centreCharacter T w i (e i a)) * c
  rw [← hh]
  ac_rfl

end CatalyticCodes.GraphWeights

#print axioms CatalyticCodes.GraphWeights.recover_weights
