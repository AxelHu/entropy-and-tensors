import SteinerMatching.Join
import SteinerMatching.Lift
import SteinerMatching.Blossom

/-! Lifting a maximum-weight perfect matching from the contracted graph. -/
noncomputable section
open Finset
namespace SteinerMatching.Dual
set_option maxHeartbeats 1000000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "k" => (Fintype.card ι : ℝ)

variable {D : Matrix ι} {p : Point ι} {S : Finset ι} {v : ι}

lemma external (sym : ∀ i j, D i j=D j i) (r : ι → ℝ) (b : Out S → ι)
    (τ : Partner (Smaller S)) {y : Out S} (hy : τ.mate none=some y) :
    (∑ j, D (rep S (b y) j) (rep S (b y) (τ.mate j))) =
      (∑ j, contract D r b j (τ.mate j))+2*r (b y) := by
  let f := fun i : Smaller S => if i=none then r (b y) else 0
  have hw (j) : D (rep S (b y) j) (rep S (b y) (τ.mate j)) =
      contract D r b j (τ.mate j)+f j+f (τ.mate j) := by
    cases j with
    | none => rw [hy];simp [rep,contract,f]
    | some i =>
      cases h : τ.mate (some i) with
      | none =>
        have hi : y=i := Option.some.inj (hy.symm.trans (h ▸ τ.invol (some i)))
        subst i
        simp [rep,contract,f,sym (b y) y.val]
      | some j => simp [rep,contract,f]
  simp_rw [hw]
  rw [sum_add_distrib,sum_add_distrib,τ.sum_perm f]
  have he : ∑ i, f i = r (b y) := by simp [f]
  rw [he];ring

omit [Fintype ι] in
lemma internal {r : ι → ℝ} (σ : Partner (S.erase v))
    (hσ : ∀ i : S.erase v, D i (σ.mate i) = r i+r (σ.mate i)) (hv : v∈S) :
    (∑ i : S.erase v, D i (σ.mate i)) + 2*r v = 2*(∑ i ∈ S,r i) := by
  simp_rw [hσ]
  rw [sum_add_distrib,σ.sum_perm (fun i => r i.val),sum_coe_sort]
  linarith only [sum_erase_add S r hv]

lemma Opt.rebuild (a : Opt D p) (sym : ∀ i j, D i j=D j i) (hs : 0 < p.2 S)
    (hm : ∀ T, 0 < p.2 T → T⊆S → S⊆T)
    (ih : ∀ d' : Matrix (Smaller S), (∀ i j, d' i j=d' j i) →
      ∃ q : Point (Smaller S), Opt d' q ∧
        ∃ τ : Partner (Smaller S), 2*expense q ≤ ∑ i, d' i (τ.mate i)) :
    ∃ m : Partner ι, 2*expense p ≤ ∑ i, D i (m.mate i) := by
  have hn : S.Nonempty := card_pos.mp (a.priced hs).pos
  choose b hb hmax using fun j : Out S => exists_max_image S (fun i => D i j.val-p.1 i) hn
  obtain ⟨q,hq,τ,hτ⟩ := ih _ (contract_symm sym p.1 b)
  obtain ⟨y,hy⟩ : ∃ y, τ.mate none=some y := by
    cases h : τ.mate none with
    | none => exact False.elim (τ.ne _ h.symm)
    | some y => exact ⟨y,rfl⟩
  obtain ⟨σ,hσ⟩ := a.critical sym hs hm (hb y)
  obtain ⟨m,hm⟩ := combine D (hb y) σ τ
  refine ⟨m,?_⟩
  rw [hm,external sym p.1 b τ hy]
  linarith only [a.lift sym hs hmax hq.toValid,internal (r:=p.1) σ hσ (hb y),hτ]

lemma Opt.free (a : Opt D p) (sym : ∀ i j, D i j=D j i) (he : Even (Fintype.card ι))
    (hz : ∀ S, p.2 S = 0) :
    ∃ m : Partner ι, 2*expense p ≤ ∑ i, D i (m.mate i) := by
  obtain ⟨m,hm⟩ := a.full sym he
  refine ⟨m,?_⟩
  simp only [expense_val,hm,edge_val,price,hz,zero_mul,sum_const_zero,sub_zero,sum_add_distrib]
  rw [m.sum_perm p.1,two_mul]
end SteinerMatching.Dual
