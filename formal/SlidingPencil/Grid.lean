import SlidingPencil.Flight
import LayerPacking.Step

/-! The grid of constraints is acyclic when ordered first by the order of
the tested element and then backwards in both heights. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

lemma cut_grid [Finite X] (hp : p.Prime) (U : Submodule ℤ X) (d : ℕ) (S : Finset (ℕ × ℕ)) :
    ∃ K ≤ U, cod p K - cod p U ≤ ∑ a ∈ S, amount p U d a ∧
      ∀ a ∈ S, frame p U d a.1 (a.2+1) ⊓ depth p (a.1+(a.2+1)) K ≤ tile p U a.1 (a.2+1) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨U,le_rfl,by simp,by simp⟩
  | @insert a S ha ih =>
    obtain ⟨K,hK,c,e⟩ := ih
    obtain ⟨N,hN,b,f⟩ := tile_cut hp U d a.1 (a.2+1) (Nat.succ_pos _)
    refine ⟨N ⊓ K,inf_le_left.trans hN,?_,?_⟩
    · rw [Finset.sum_insert ha,amount];linarith [cod_mod (p:=p) hN hK]
    intro z hz
    obtain rfl | h := Finset.mem_insert.mp hz
    · exact le_trans (inf_le_inf_left _ (depth_mono inf_le_left _)) b
    exact le_trans (inf_le_inf_left _ (depth_mono inf_le_right _)) (e z h)

variable {U K : Submodule ℤ X} {d R : ℕ}

lemma visit (hK : K ≤ U) (hR : depth p R U = ⊤)
    (cut : ∀ i < R, ∀ j, 0 < j → j ≤ d → frame p U d i j ⊓ depth p (i+j) K ≤ tile p U i j)
    (a i j : ℕ) (hj : j ≤ d) (x : X) (hx : x ∈ depth p (i+j) K) (ha : p^a • x = 0) :
    x ∈ tile p U i j := by
  by_cases hi : R ≤ i
  · exact (show depth p i U ≤ tile p U i j from le_sup_left)
      (depth_incr U hi (show x ∈ depth p R U by rw [hR];trivial))
  by_cases hj' : j = 0
  · subst j
    exact (show depth p i U ≤ tile p U i 0 from le_sup_left) (depth_mono hK i hx)
  by_cases h : a = 0
  · subst a
    simp only [pow_zero,one_smul] at ha
    rw [ha];exact Submodule.zero_mem _
  apply cut i (by omega) j (by omega) hj
  refine ⟨⟨⟨?_,?_⟩,?_⟩,hx⟩
  · exact visit hK hR cut a (i+1) (j-1) (by omega) x (by
      rw [show i+1+(j-1)=i+j by omega];exact hx) ha
  · cases i with
    | zero => simp [prior]
    | succ i =>
      rw [show i+1+j=i+j+1 by omega,depth_add] at hx
      exact visit hK hR cut (a-1) i j hj (p^1 • x) hx (by
        rw [←mul_smul,←pow_add,Nat.sub_add_cancel (by omega)];exact ha)
  split_ifs with e
  · exact visit hK hR cut a i (j+1) e x (depth_incr K (by omega) hx) ha
  trivial
termination_by (a,R-i,d-j)
decreasing_by
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ (by omega))
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.right _ (by omega))

theorem simultaneous_tiles [Finite X] (hp : p.Prime) (hX : Primary p X)
    (U : Submodule ℤ X) (d : ℕ) :
    ∃ K ≤ U, cod p K ≤ (1+(d:ℝ))*cod p U ∧
      ∀ i j, j ≤ d → depth p (i+j) K ≤ tile p U i j := by
  obtain ⟨R,hR⟩ := exists_nat_ge (cod p U)
  obtain ⟨K,hK,c,e⟩ := cut_grid hp U d (Finset.range R ×ˢ Finset.range d)
  refine ⟨K,hK,by linarith [full_cost (p:=p) U R d],?_⟩
  intro i j hj x hx
  obtain ⟨a,ha⟩ := hX x
  apply visit hK (top_depth hp hX U hR) _ a i j hj x hx ha
  intro u hu v hv hv'
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  exact e (u,w) (Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hu,Finset.mem_range.mpr (show w < d by omega)⟩)

#print axioms simultaneous_tiles

end
end SlidingPencil
