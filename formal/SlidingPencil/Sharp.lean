import SlidingPencil.Diagonal
import SlidingPencil.Sizes

/-! No saving on the universal shift: at least d+1 times the original
label cost can be necessary, even with a single cyclic quotient. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma has_socle (hX : Primary p X) {K : Submodule ℤ X} (hK : K ≠ ⊥) :
    ∃ w ∈ K, w ≠ 0 ∧ p • w = 0 := by
  classical
  obtain ⟨x,hx,hx'⟩ := K.exists_mem_ne_zero_of_ne_bot hK
  have h := hX x
  obtain ⟨n,hn⟩ : ∃ n, Nat.find h = n+1 := by
    apply Nat.exists_eq_succ_of_ne_zero
    intro e
    have f := Nat.find_spec h
    rw [e,pow_zero,one_smul] at f
    exact hx' f
  have f := Nat.find_spec h
  rw [hn,pow_succ',mul_smul] at f
  exact ⟨_,K.nsmul_mem hx (p^n),Nat.find_min h (m:=n) (by omega),f⟩

open Sharp

theorem rigidity {d M : ℕ} [NeZero p] (hd : d ≤ M)
    {K : Submodule ℤ (Family p M d)}
    (e : ∀ t : ℕ, d ≤ t → ∀ x ∈ depth p t K,
        ∃ y ∈ depth p (t-d) (source p M d), p^t • x = p^t • y) :
    K = ⊥ := by
  classical
  by_contra h
  obtain ⟨w,hw,hne,hw'⟩ := has_socle (Sharp.primary p M d) h
  let S : Finset (Fin (d+1)) := Finset.univ.filter (fun j => w j ≠ 0)
  have hS : S.Nonempty := by
    by_contra h'
    exact hne (funext fun j => show w j = 0 from by
      by_contra hj
      exact h' ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩⟩)
  let i := S.min' hS
  have hi : w i ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  obtain ⟨x,hx⟩ := socle_root w i hw' (fun j hj => by
    by_contra hj'
    exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj'⟩)))
  obtain ⟨y,hy,e'⟩ := e (M+2*i.val) (by omega) x (mem_depth.mpr (hx.symm ▸ hw))
  rw [hx] at e'
  have hpy : p^(M+2*i.val+1) • y = 0 := by rw [pow_succ',mul_smul,←e',hw']
  have hm : marker p M d (p^(M+i.val) • y) = 0 :=
    depth_incr (p:=p) (source p M d) (show M+2*i.val-d ≤ M+i.val by omega) hy
  rw [map_nsmul] at hm
  exact hi ((congrFun e' i).trans (triangular y i hpy hm))

theorem sharp {d M : ℕ} [NeZero p] (hp : p.Prime) (hd : d ≤ M)
    (K : Submodule ℤ (Family p M d))
    (e : ∀ t : ℕ, d ≤ t → ∀ x ∈ depth p t K,
        ∃ y ∈ depth p (t-d) (source p M d), p^t • x = p^t • y) :
    cod p K = (1+(d:ℝ)) * cod p (source p M d) ∧
      cod p (source p M d) = ((M+d+1:ℕ):ℝ) := by
  rw [rigidity hd e]
  exact ⟨total_cost hp, source_cost hp⟩

#print axioms sharp
end
end SlidingPencil
