import CatalyticCodes.GraphCovariance

/-! # Rigidity of actual pairing graph tensors under local invertibles -/

open scoped BigOperators
namespace CatalyticCodes.GraphRigidity

open ClosedStar GraphCoefficients CoordinateAction GraphIsometry GraphCovariance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable {A B : V → Type*} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]
variable [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)]
variable [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)]

abbrev SiteChange (A B : V → Type*) := ∀ j, (A j → ℂ) ≃ₗ[ℂ] (B j → ℂ)

/-- The full finite local action, not an assumed monomial action. -/
noncomputable def productAction (L : SiteChange A B) (a : Words A → ℂ) : Words B → ℂ :=
  (kernel (fun i => (L i).toLinearMap.toMatrix')).mulVec a

def Isometry (S : System G A) (T : System G B) (f : ∀ i, A i ≃+ B i) : Prop :=
  ∀ i j (h : G.Adj i j) x y, S.edge i j h x y = T.edge i j h (f i x) (f j y)

omit [DecidableEq V] [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)] in
private lemma amplitude_eq_of_isometry (S : System G A) (T : System G B)
    (f : ∀ i, A i ≃+ B i) (h : Isometry S T f) (w : Words A) :
    T.amplitude (fun i => f i (w i)) = S.amplitude w := by
  classical
  unfold System.amplitude graphPhase
  apply Finset.prod_congr rfl
  intro p _
  induction p using Sym2.inductionOn with
  | _ i j =>
    simp only [pairTerm_mk]
    by_cases e : G.Adj i j
    · simp only [S.phases_edge e, T.phases_edge e]
      exact (h i j e _ _).symm
    · simp [S.phases.off_edge e,T.phases.off_edge e]

omit [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
  [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] in
/-- Expanding the standard elementary arrays turns a product of monomial
maps into a coefficient equation with the product of the on-site weights. -/
theorem monomial_action (L : SiteChange A B) (f : ∀ i, A i ≃ B i)
    (κ : ∀ i, A i → ℂ) (h : ∀ i g b, L i g b = κ i ((f i).symm b) * g ((f i).symm b))
    (a : Words A → ℂ) (x : Words A) :
    productAction L a (fun i => f i (x i)) = (∏ i, κ i (x i)) * a x := by
  classical
  have hv (u : Words A) (i : V) :
      (L i).toLinearMap.toMatrix' (f i (x i)) (u i) =
        κ i (x i) * (Pi.single (u i) 1 : A i → ℂ) (x i) := by
    rw [LinearMap.toMatrix'_apply]
    change L i (Pi.single (u i) 1) (f i (x i)) = _
    rw [h, (f i).symm_apply_apply]
  unfold productAction
  change (∑ u : Words A, kernel _ (fun i => f i (x i)) u * a u) = _
  rw [Finset.sum_eq_single x]
  · simp [hv]
  · intro u _ hu
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ u i := by
      by_contra! he
      exact hu (funext he).symm
    have hz : kernel (fun i => (L i).toLinearMap.toMatrix') (fun i => f i (x i)) u = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hv, hi]
    rw [hz,zero_mul]
  · simp

variable [∀ j, Fintype (G.neighborSet j)] [DecidableRel G.Adj]

private theorem local_monomial (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j)
    (L : SiteChange A B) (change_state : T.amplitude = productAction L S.amplitude) (j : V) :
    ∃ f : A j ≃ B j, ∃ κ : A j → ℂ, (∀ x, κ x ≠ 0) ∧
      ∀ g b, L j g b = κ (f.symm b) * g (f.symm b) := by
  classical
  obtain ⟨i,h⟩ := (G.degree_pos_iff_exists_adj j).mp (by have := degree j; omega)
  let F (j : V) := (L j).toLinearMap.toMatrix'
  let H (j : V) := (L j).symm.toLinearMap.toMatrix'
  have hF (j : V) : H j * F j = 1 := by
    unfold H F
    rw [← LinearMap.toMatrix'_comp]
    simp
  have hH (j : V) : F j * H j = 1 := by
    unfold H F
    rw [← LinearMap.toMatrix'_comp]
    simp
  apply MonomialAxis.normalizer
  intro d
  let D := H j * Matrix.diagonal d * F j
  have diag := diag_transport G i S T girth degree F H hF hH change_state
    (⟨j,G.symm h⟩ : G.neighborSet i) (Matrix.diagonal d)
    (fun a b hab => Matrix.diagonal_apply_ne _ hab)
  have hD : D = Matrix.diagonal (fun x => D x x) := by
    ext x y
    by_cases he : x = y
    · subst y; simp
    · rw [Matrix.diagonal_apply_ne _ he]
      exact diag x y he
  refine ⟨fun x => D x x, fun g b => ?_⟩
  have hc : F j * D = Matrix.diagonal d * F j := by
    unfold D
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hH, Matrix.one_mul]
  have hd (x : A j → ℂ) : (F j).mulVec x = L j x := LinearMap.toMatrix'_mulVec _ _
  have eqD : D.mulVec g = fun a => D a a * g a := by
    funext a
    conv_lhs => rw [hD]
    exact Matrix.mulVec_diagonal _ _ _
  calc
    d b * L j g b = (Matrix.diagonal d * F j).mulVec g b := by
      rw [← Matrix.mulVec_mulVec g (Matrix.diagonal d) (F j), hd, Matrix.mulVec_diagonal]
    _ = (F j * D).mulVec g b := by rw [hc]
    _ = L j (fun a => D a a * g a) b := by
      rw [← Matrix.mulVec_mulVec g (F j) D, hd, eqD]

/-- Forward rigidity: every arbitrary local linear equivalence is
monomial, and its centered permutations are a pairing-system isometry. -/
theorem recover (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j)
    (L : SiteChange A B) (change_state : T.amplitude = productAction L S.amplitude) :
    ∃ (f : ∀ j, A j ≃ B j) (κ : ∀ j, A j → ℂ) (e : ∀ i, A i ≃+ B i),
      (∀ j x, κ j x ≠ 0) ∧
      (∀ j g b, L j g b = κ j ((f j).symm b) * g ((f j).symm b)) ∧
      (∀ j x, e j x = f j x - f j 0) ∧ Isometry S T e := by
  classical
  choose f κ hn hw using local_monomial S T girth degree L change_state
  have hm (w : Words A) :
      T.amplitude (fun j => f j (w j)) = (∏ j, κ j (w j)) * S.amplitude w := by
    rw [change_state, monomial_action L f κ hw]
  have adjacent j := (G.degree_pos_iff_exists_adj j).mp (by have := degree j; omega)
  obtain ⟨e,he,hi⟩ := isometry_of_monomial S T adjacent f κ hn hm
  exact ⟨f,κ,e,hn,hw,he,hi⟩

omit [∀ j, Fintype (G.neighborSet j)] [DecidableRel G.Adj] [∀ j, DecidableEq (B j)] in
/-- The converse is an explicit relabelling local linear equivalence. -/
theorem of_isometry (S : System G A) (T : System G B)
    (f : ∀ i, A i ≃+ B i) (h : Isometry S T f) :
    ∃ L : SiteChange A B, T.amplitude = productAction L S.amplitude := by
  classical
  let L (i : V) := LinearEquiv.funCongrLeft ℂ ℂ (f i).toEquiv.symm
  refine ⟨L,?_⟩
  funext w
  let x (i : V) := (f i).symm (w i)
  have hx : (fun i => f i (x i)) = w := by funext i; exact (f i).apply_symm_apply _
  rw [← hx]
  change T.amplitude (fun i => (f i).toEquiv (x i)) =
    productAction L S.amplitude (fun i => (f i).toEquiv (x i))
  have hm (i : V) (g : A i → ℂ) (b : B i) : L i g b =
      (1 : ℂ) * g ((f i).toEquiv.symm b) := by
    change g ((f i).toEquiv.symm b) = _
    rw [one_mul]
  rw [monomial_action L (fun i => (f i).toEquiv) (fun _ _ => 1) hm]
  simpa using amplitude_eq_of_isometry S T f h x

theorem rigidity (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j) :
    (∃ L : SiteChange A B, T.amplitude = productAction L S.amplitude) ↔
      ∃ f : ∀ i, A i ≃+ B i, Isometry S T f := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨_,_,e,_,_,_,he⟩ := recover S T girth degree L hL
    exact ⟨e,he⟩
  · rintro ⟨f,hf⟩
    exact of_isometry S T f hf


/-- The precise positive normalizing factor in the manuscript. -/
noncomputable def normalization (A : V → Type*) [∀ i, Fintype (A i)] : ℂ :=
  ∏ i, ((Real.sqrt (Fintype.card (A i) : ℝ) : ℝ) : ℂ)⁻¹

noncomputable def normalized (S : System G A) : Words A → ℂ :=
  fun w => normalization A * S.amplitude w

omit [DecidableEq V] in
theorem normalization_ne_zero (A : V → Type*)
    [∀ i, Fintype (A i)] [∀ i, AddCommGroup (A i)] : normalization A ≠ 0 := by
  unfold normalization
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (Real.sqrt_pos_of_pos (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A i))))))

omit [DecidableEq V] [∀ j, DecidableEq (A j)] [∀ j, DecidableEq (B j)]
  [∀ j, AddCommGroup (A j)] [∀ j, AddCommGroup (B j)] in
private lemma normalization_eq (L : SiteChange A B) : normalization A = normalization B := by
  unfold normalization
  apply Finset.prod_congr rfl
  intro i _
  have h := LinearEquiv.finrank_eq (L i)
  rw [Module.finrank_fintype_fun_eq_card,Module.finrank_fintype_fun_eq_card] at h
  rw [h]

omit [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)]
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] in
theorem productAction_smul (L : SiteChange A B) (a : Words A → ℂ) (c : ℂ) :
    productAction L (c • a) = c • productAction L a := by
  unfold productAction
  exact Matrix.mulVec_smul _ _ _

omit [∀ j, Fintype (G.neighborSet j)] [DecidableRel G.Adj] [∀ j, DecidableEq (B j)] in
theorem normalized_action_iff (S : System G A) (T : System G B) (L : SiteChange A B) :
    normalized T = productAction L (normalized S) ↔ T.amplitude = productAction L S.amplitude := by
  have hn := normalization_eq L
  have hne := normalization_ne_zero A
  change normalization B • T.amplitude = productAction L (normalization A • S.amplitude) ↔ _
  rw [← hn, productAction_smul]
  constructor
  · intro h
    funext w
    exact mul_left_cancel₀ hne (congrFun h w)
  · intro h
    rw [h]

/-- Endpoint of the equivalence assertion for the normalized coefficients
of the actual global graph states. -/
theorem normalized_rigidity (S : System G A) (T : System G B)
    (girth : 5 ≤ G.egirth) (degree : ∀ j, 2 ≤ G.degree j) :
    (∃ L : SiteChange A B, normalized T = productAction L (normalized S)) ↔
      ∃ f : ∀ i, A i ≃+ B i, Isometry S T f := by
  simp only [normalized_action_iff, rigidity S T girth degree]

end CatalyticCodes.GraphRigidity

#print axioms CatalyticCodes.GraphRigidity.recover
#print axioms CatalyticCodes.GraphRigidity.rigidity

#print axioms CatalyticCodes.GraphRigidity.normalized_rigidity
