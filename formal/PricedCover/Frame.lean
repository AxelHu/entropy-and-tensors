import PricedCover.Basis

/-! Pull team decompositions through coordinate changes.
The upper bound applies to all multilinear maps on free inputs,
not just to the replicated examples. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

variable [Fintype V] [NeZero p] [Fintype I] [DecidableEq I]
    {T : Data p m I V → Cyc p m}

omit [Fintype I] in
lemma pull_cost (K : Obs p m V) (f : Axis p m V →ₗ[ℤ] Axis p m V) :
    size (K.mkQ.comp f).ker ≤ size K := by
  classical
  let g := K.mkQ.comp f
  change Nat.card ((V → Cyc p m) ⧸ g.ker) ≤ _
  rw [Nat.card_congr (LinearMap.quotKerEquivRange g).toEquiv]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

omit [Fintype I] in
lemma pull_team {F : Family I} {b : I → ℕ} (ok : Fits T F b)
    (f : I → Axis p m V →ₗ[ℤ] Axis p m V) :
    Fits (fun x => T fun i => f i (x i)) F b := by
  obtain ⟨K,⟨J,fJ,A,ha,hz,eq⟩,le⟩ := ok
  let P : Data p m I V → Data p m I V := fun x i => f i (x i)
  have u (x : Data p m I V) (i : I) (v : Axis p m V) :
      P (update x i v) = update (P x) i (f i v) := by
    funext j
    by_cases e : j = i
    · subst j; simp [P]
    simp [P,e]
  refine ⟨fun i => ((K i).mkQ.comp (f i)).ker,
    ⟨J,fJ,fun j x => A j (P x),?_,?_,fun x => eq (P x)⟩,
    fun i => (pull_cost _ _).trans (le i)⟩
  · intro j x i a b
    dsimp only
    rw [u,u,u,map_add]
    exact ha j _ _ _ _
  intro j
  obtain ⟨s,hs,jz⟩ := hz j
  refine ⟨s,hs,fun x hx => jz _ (fun i hi => ?_)⟩
  have q : (K i).mkQ (P x i) = 0 := hx i hi
  exact (Submodule.Quotient.mk_eq_zero _).mp q

lemma factor_basis (hp : p.Prime) (multi : DataMulti T) (K : I → Obs p m V)
    (box : ∀ x, (∀ i, x i ∈ K i) → T x = 0) :
    let c := fun e => min m (Prices (fun i => price (K i) hp) e)
    ∃ (z : Tags p m I V) (f : I → Axis p m V →ₗ[ℤ] Axis p m V),
      ∀ x, T x = fixed c z (fun i => f i (x i)) := by
  intro c
  choose B bij basis using fun i => basis_exists hp (K i)
  let f := fun i => (LinearEquiv.ofBijective (frame (B i)) (bij i)).symm.toLinearMap
  have ht (e : I → V) : p^(c e) • T (fun i => B i (e i)) = 0 := by
    unfold c
    rcases min_choice m (Prices (fun i => price (K i) hp) e) with a|a
    · rw [a];exact kill _
    rw [a,Prices,←data_scale multi univ (fun i => price (K i) hp (e i))]
    exact box _ fun i => by simpa [localScale] using basis i (e i)
  choose z hz using fun e => up_range hp (min_le_left m
    (Prices (fun i => price (K i) hp) e)) _ (ht e)
  refine ⟨fun e => ((z e).val:ℤ),f,fun x => ?_⟩
  let y := fun i => f i (x i)
  have e : x = fun i => frame (B i) (y i) := funext fun i =>
    (LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (frame (B i)) (bij i)) (x i)).symm
  refine (congrArg T e).trans ((expand_basis multi B y).trans ?_)
  unfold fixed tensor
  exact sum_congr rfl fun j _ => congrArg ((∏ i, y i (j i)) * ·) (hz j).symm

lemma free_support (hp : p.Prime) (multi : DataMulti T)
    {b : I → ℕ} (ok : Fits T (together I) (fun i => p^(b i))) :
    ∃ h : I → V → ℕ, (∀ i, (∑ v, h i v) ≤ b i) ∧
    ∀ (F : Family I) (_ : Valid F) (a : I → V → ℕ),
      Covers F (fun e => min m (Prices h e)) a →
      Fits T F (fun i => p^(∑ v, a i v)) := by
  obtain ⟨K,⟨J,fJ,A,_,hz,eq⟩,le⟩ := ok
  have box (x : Data p m I V) (hx : ∀ i, x i ∈ K i) : T x = 0 := by
    rw [eq]
    apply sum_eq_zero
    intro j _
    obtain ⟨_,_,u⟩ := hz j
    exact u _ fun i _ => hx i
  obtain ⟨z,f,e⟩ := factor_basis hp multi K box
  refine ⟨fun i => price (K i) hp,fun i =>
    (Nat.pow_le_pow_iff_right hp.one_lt).mp ((price_cost _ hp).trans (le i)),?_⟩
  intro F hf a h
  rw [funext e]
  exact pull_team ⟨_,scalar_from_cover hp hf h z,fun i => coord_cost hp _⟩ f

variable [Nonempty I] {r n : ℕ}

theorem free_gap (hp : p.Prime)
    (hm : m = Fintype.card I * n + r + 1) (hr : r ≤ Fintype.card I)
    (multi : DataMulti T)
    {b : I → ℕ} (ok : Fits T (together I) (fun i => p^(b i))) :
    ∃ f : I → ℕ, Fits T (apart I) (fun i => p^(f i)) ∧
      Fintype.card I*((n+1)*(n+2))*(∑ i, f i) ≤
      m*(2*Fintype.card I*(n+1)+1-m)*(∑ i, b i) := by
  obtain ⟨h,le,good⟩ := free_support hp multi ok
  let c := fun e => min m (Prices h e)
  have add : AddCover c h := fun e => min_le_right _ _
  obtain ⟨a,ha,sz⟩ := cap_bound hm hr (fun e => min_le_left m (Prices h e)) add
  exact ⟨fun i => ∑ v, a i v,good _ apart_valid a ((power_iff _ _).mp ha),
    sz.trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ => le i))⟩

end
end PricedCover
