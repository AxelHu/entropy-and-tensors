import BiasSpectrum.Density

/-! A bound depending only on arity and the bias threshold, independent
of the prime factors and of the dimensions of the original data. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


def conductor : ℕ → ℝ → ℕ
  | 0, _ => 1
  | k+1, ε => conductor k (ε/2) * (⌊2/ε⌋₊).factorial

lemma conductor_pos (k : ℕ) (ε : ℝ) : 0 < conductor k ε := by
  induction k generalizing ε with
  | zero => simp [conductor]
  | succ k ih => exact Nat.mul_pos (ih _) (Nat.factorial_pos _)

open Free

theorem conductor_bound [Fintype A] (χ : AddChar A ℂ) {n : κ → ℕ}
    {s : Slot κ} {f : Data N n → A} {ε : ℝ} (hf : Atom s f)
    (hε : 0 < ε) (hb : ε ≤ bias χ f) {k : ℕ} (hk : s.val.card = k) :
    ∀ x, χ (conductor k ε • f x) = 1 := by
  induction k generalizing f s ε with
  | zero => exact ((Finset.card_pos.mpr s.property).ne' hk).elim
  | succ k ih =>
    by_cases h : k = 0
    · have hh := hf.singleton (by omega)
      have hz : χ.compAddMonoidHom (packHom f hh) = 0 := by
        by_contra he
        have hn : mean χ f = 0 := AddChar.expect_eq_zero_iff_ne_zero.mpr he
        rw [bias,hn,norm_zero] at hb
        exact hε.not_ge hb
      intro x
      have hc : χ (f x) = 1 := DFunLike.congr_fun hz x
      rw [χ.map_nsmul_eq_pow,hc,one_pow]
    obtain ⟨i,hi⟩ := s.property
    have hn : (s.val.erase i).card = k := by rw [Finset.card_erase_of_mem hi,hk];omega
    let t : Slot κ := ⟨s.val.erase i,Finset.card_pos.mp (by omega)⟩
    have ht : Free.Multi (insert i t.val) f := by
      rw [show insert i t.val = s.val from Finset.insert_erase hi]
      exact hf
    have hs : Switch (flip (input (X:=Source N n) i)) := by
      intro x y;funext j
      by_cases he : i = j <;> simp [flip,input,he]
    rw [conductor]
    apply inflate (hf.1 i hi) hs (fun x => by funext j;simp [input]) χ hε hb
    intro y hy
    exact ih (s:=t) (f:=fun x => f (input i x y))
      (Free.freeze (s:=t.val) (Finset.notMem_erase i _) ht y) (by positivity) hy hn

lemma from_root {z : ℂ} (hz : z^N = 1) : ∃ a : ZMod N, ZMod.stdAddChar a = z := by
  have hn : z ≠ 0 := fun h => by
    rw [h,zero_pow (NeZero.ne N)] at hz
    exact zero_ne_one hz
  let w : rootsOfUnity N ℂ := ⟨Units.mk0 z hn,(mem_rootsOfUnity _ _).mpr (by
    ext;exact hz)⟩
  obtain ⟨a,ha⟩ := surjective_rootsOfUnityCircleEquiv_comp_rootsOfUnityAddChar N w
  exact ⟨a,congrArg (fun v : rootsOfUnity N ℂ => (v.val : ℂ)) ha⟩

lemma convert_phase {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f)
    (χ : AddChar A ℂ) (hn : ∀ x, χ (N • f x) = 1) :
    ∃ ν ∈ genuine κ (ZMod N), coeff ZMod.stdAddChar ν = bias χ f := by
  choose g hg using fun x => from_root (N:=N)
    (show χ (f x) ^ N = 1 by rw [←χ.map_nsmul_eq_pow,hn])
  have h : ∀ i, LinearAt (input i) g := by
    intro i x y z
    apply ZMod.injective_stdAddChar
    rw [AddChar.map_add_eq_mul,hg,hg,hg,hf i x y z,χ.map_add_eq_mul]
  refine ⟨law g,mem_genuine h,?_⟩
  change bias ZMod.stdAddChar g = _
  simp only [bias,mean,hg]

#print axioms conductor_bound
#print axioms convert_phase

end
end BiasSpectrum
