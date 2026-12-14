import SlidingPencil.Rate
import SlidingPencil.Ledger
import LayerPacking.Characters

/-! A pivot at many heights. An unscaled character is paid for only when its
restriction survives a chosen power; the generators themselves are taken before scaling. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite W] [IsAddCyclic W]
  {K V : Submodule ℤ X} {L U : Submodule ℤ Y} {s n : ℕ}

omit [Finite Y] [Finite W] [IsAddCyclic W] in
lemma pivot_list (hp : p.Prime) (hX : Primary p X) (D : Pair X Y W) (q : ℕ) :
    ∃ S : Finset X, (S.card:ℝ) ≤ dropP p (depth p q D.ker) ∧
      ∀ t ≥ q, ∀ y : Y, (∀ x ∈ S, p^t • D x y = 0) → ∀ x, p^t • D x y = 0 := by
  obtain ⟨S,hS,c⟩ := generate_bound hp hX (depth p q D.ker)
  refine ⟨S,c,?_⟩
  intro t ht y h x
  let f := p^t • D.flip y
  have hm : depth p q D.ker ≤ f.ker := by
    intro z hz
    have h' := depth_incr D.ker ht hz
    rw [←ker_smul,LinearMap.mem_ker] at h'
    exact LinearMap.congr_fun h' y
  have hs : span ℤ (S : Set X) ≤ f.ker := span_le.mpr fun z hz => h z hz
  exact (hS.trans (sup_le hm hs)) (show x ∈ (⊤ : Submodule ℤ X) from Submodule.mem_top)

lemma one_side (hp : p.Prime) (hX : Primary p X) (D : Pair X Y W)
    (hk : K ≤ V) (hl : L ≤ U)
    (hv : ∀ x ∈ V, ∀ y ∈ U, p^s • D x y = 0) (n q : ℕ) :
    ∃ L' ≤ L, cod p L' ≤ cod p L + ((s+n:ℕ):ℝ) *
      dropP p (depth p q (block (p^s • D) (depth p n K) (depth p n L)).ker) ∧
      ∀ t, s+q ≤ t → t ≤ n → ∀ y ∈ depth p t L', ∀ x ∈ depth p n K, p^t • D x y = 0 := by
  let F := depth p n K
  let G := depth p n L
  let A := block (p^s • D) F G
  obtain ⟨S,c,h⟩ := pivot_list hp (in_block hX F) A q
  have hb : ∀ x ∈ S, ∀ y ∈ L, p^(s+n) • D x.val y = 0 := by
    intro x _ y hy
    have h' := hv _ (hk (mem_depth.mp x.property)) y (hl hy)
    rw [map_nsmul,LinearMap.smul_apply] at h'
    rw [pow_add,mul_smul];exact h'
  obtain ⟨L',hL,hc,e⟩ := list_cut hp L (fun x : F => D x.val) S (n:=s+n) hb
  refine ⟨L',hL,hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg _))),?_⟩
  intro t ht hn y hy x hx
  have hy' : y ∈ G := depth_incr L hn (depth_mono hL t hy)
  have ht' : t = (t-s)+s := by omega
  have hu (a : F) : p^(t-s) • A a ⟨y,hy'⟩ = p^t • D a.val y := by
    change p^(t-s) • p^s • D a.val y = _
    rw [←mul_smul,←pow_add,←ht']
  rw [←hu ⟨x,hx⟩]
  refine h (t-s) (by omega) _ (fun a ha => ?_) _
  rw [hu,←map_nsmul]; exact e _ ha _ (mem_depth.mp hy)

end
end SlidingPencil
