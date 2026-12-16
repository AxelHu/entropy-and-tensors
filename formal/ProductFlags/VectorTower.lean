import ProductFlags.Towers
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Algebraize

/-! An attaining flag in the algebraic closure of every prime field. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section
open Module

private theorem one_more {K D : Type*} [Field K] [Field D] [Algebra K D]
    (U H : Submodule K D) (e : U ≤ H) (lt : finrank K U < finrank K H) :
    ∃ V, U ≤ V ∧ V ≤ H ∧ finrank K V = finrank K U + 1 := by
  haveI := finite_of_finrank_pos (Nat.zero_le _ |>.trans_lt lt)
  haveI := Submodule.finiteDimensional_of_le e
  obtain ⟨x,hx,nx⟩ : ∃ x ∈ H, x ∉ U := by
    by_contra! h
    exact lt.not_ge (Submodule.finrank_mono (show H ≤ U from fun x hx => h x hx))
  have dx := Submodule.disjoint_span_singleton.mpr (show x ∈ U → x = 0 from
    fun h => (nx h).elim)
  have ex : x ≠ 0 := fun h => nx (h.symm ▸ U.zero_mem)
  refine ⟨U ⊔ K ∙ x,le_sup_left,sup_le e (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)),?_⟩
  have eq := Submodule.finrank_sup_add_finrank_inf_eq U (K ∙ x)
  rw [disjoint_iff.mp dx,finrank_span_singleton ex] at eq
  simpa using eq

private theorem common_image {K E L : Type*} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [Normal K E] (f g : E →ₐ[K] L) (x : E) :
    ∃ y, g y = f x := by
  algebraize [g.toRingHom]
  refine ⟨f.restrictNormal E x,?_⟩
  simpa only [RingHom.id_apply] using f.restrictNormal_commutes E x

variable (p : ℕ) [Fact p.Prime]
private abbrev Base := ZMod p
private abbrev World := AlgebraicClosure (Base p)
private abbrev Piece (k : ℕ) := GaloisField p (2^k)
private def emb (k : ℕ) : Piece p k →ₐ[Base p] World p := IsAlgClosed.lift
private def floorSpace (k : ℕ) : Submodule (Base p) (World p) := (emb p k).toLinearMap.range

private theorem piece_degree (k : ℕ) :
    finrank (Base p) (Piece p k) = 2^k :=
  GaloisField.finrank p (by positivity)

private theorem floor_size (k : ℕ) :
    finrank (Base p) (floorSpace p k) = 2^k :=
  (LinearMap.finrank_range_of_inj (f := (emb p k).toLinearMap)
    (emb p k).injective).trans (piece_degree p k)

private theorem floors_mono : Monotone (floorSpace p) := by
  intro j k e
  have hj := piece_degree p j
  have hk := piece_degree p k
  haveI : NeZero (2^k : ℕ) := ⟨by positivity⟩
  obtain ⟨i⟩ : Nonempty (Piece p j →ₐ[Base p] Piece p k) :=
    FiniteField.nonempty_algHom_of_finrank_dvd (by rw [hj,hk]; exact pow_dvd_pow 2 e)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := common_image (emb p j) ((emb p k).comp i) x
  exact ⟨i y,hy⟩

theorem linear_example :
    ∃ A : ℕ → Submodule (ZMod p) (AlgebraicClosure (ZMod p)),
      Monotone A ∧ (∀ n, finrank (ZMod p) (A n) = n) ∧
        ∀ n, 1 ≤ n → finrank (ZMod p) ↥(A (n+1) * A (n+1)) = block n := by
  obtain ⟨A,ma,ea,ba⟩ := thread (fun X : Submodule (Base p) (World p) => finrank (Base p) X)
    (floorSpace p) (floors_mono p) (floor_size p) ⊥ (by simp)
    (fun _ => bot_le) (fun k X => one_more X (floorSpace p k))
  refine ⟨A,ma,ea,forced (linear_schedule A A ma ma ea ea) ?_⟩
  intro n k e
  haveI := finite_of_finrank_pos (show 0 < finrank (Base p) (floorSpace p k)
    from (floor_size p k).symm ▸ (by positivity : 0 < (2^k : ℕ)))
  refine le_trans (Submodule.finrank_mono ?_) (floor_size p k).le
  apply Submodule.mul_le.mpr
  intro x hx y hy
  obtain ⟨u,eu⟩ := ba (n+1) k e hx
  obtain ⟨v,ev⟩ := ba (n+1) k e hy
  exact ⟨u*v,by rw [← eu,← ev]; exact map_mul (emb p k) u v⟩
end

end ProductFlags
