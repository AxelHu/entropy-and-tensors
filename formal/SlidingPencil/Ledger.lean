import SlidingPencil.Generate

/-! Only projected dimensions count. The ledger telescopes across disjoint windows. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

def tally (p : ℕ) (V : Submodule ℤ X) (W : Submodule ℤ Y)
    (K : Submodule ℤ X) (L : Submodule ℤ Y) (t : ℕ) : ℝ :=
  cod p (V ⊔ depth p t K) + cod p (W ⊔ depth p t L)

variable [Finite X] [Finite Y] {V K K' : Submodule ℤ X} {U L L' : Submodule ℤ Y}

lemma tally_nonneg (t : ℕ) : 0 ≤ tally p V U K L t := add_nonneg (cod_nonneg _) (cod_nonneg _)

lemma tally_bound (t : ℕ) : tally p V U K L t ≤ cod p V + cod p U :=
  add_le_add (cod_anti le_sup_left) (cod_anti le_sup_left)

lemma tally_mono (hk : K' ≤ K) (hl : L' ≤ L) {s t : ℕ} (h : s ≤ t) :
    tally p V U K L t ≤ tally p V U K' L' s :=
  add_le_add (cod_anti (sup_le_sup_left ((depth_mono hk s).trans (depth_incr K h)) _))
    (cod_anti (sup_le_sup_left ((depth_mono hl s).trans (depth_incr L h)) _))

omit [Finite Y] in
lemma ledger (V F N : Submodule ℤ X) (hn : N ≤ F) :
    cod p ((V ⊔ N).comap F.subtype) = cod p (V ⊔ N) - cod p (V ⊔ F) := by
  rw [cod_inside,cod,cod,cod,cod,← sub_div,← sub_div]
  have h := modulus F (V ⊔ N)
  have e : F ⊔ (V ⊔ N) = V ⊔ F := by rw [sup_comm F, sup_assoc,sup_eq_right.mpr hn]
  rw [e] at h
  congr 1;linarith

omit [Finite X] [Finite Y] in
lemma spill {D : Pair X Y W} {F M : Submodule ℤ X} {G N : Submodule ℤ Y}
    (hm : M ≤ F) (_hn : N ≤ G)
    (hv : ∀ x ∈ V, ∀ y ∈ U, D x y = 0)
    (hx : ∀ x ∈ M, ∀ y ∈ G, D x y = 0)
    (hy : ∀ y ∈ N, ∀ x ∈ F, D x y = 0) :
    ∀ x ∈ (V ⊔ M).comap F.subtype, ∀ y ∈ (U ⊔ N).comap G.subtype,
      block D F G x y = 0 := by
  intro x h y k
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp h)
  obtain ⟨c,hc,d,hd,ke⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp k)
  change a+b = x.val at he
  change c+d = y.val at ke
  have h₁ : a ∈ F := by rw [←add_sub_cancel_right a b,he];exact F.sub_mem x.property (hm hb)
  have h₂ : c+d ∈ G := ke.symm ▸ y.property
  change D x.val y.val = 0
  rw [←he,←ke,map_add D,LinearMap.add_apply,hx b hb _ h₂,map_add,hv a ha c hc,hy d hd a h₁]
  simp

lemma tally_rank [Finite W] [IsAddCyclic W] {D : Pair X Y W}
    {s t : ℕ} (h : s ≤ t) (hk : K' ≤ K) (hl : L' ≤ L)
    (hv : ∀ x ∈ V, ∀ y ∈ U, D x y = 0)
    (hx : ∀ x ∈ depth p s K', ∀ y ∈ depth p t L, D x y = 0)
    (hy : ∀ y ∈ depth p s L', ∀ x ∈ depth p t K, D x y = 0) :
    cod p (block D (depth p t K) (depth p t L)).ker ≤
      tally p V U K' L' s - tally p V U K L t := by
  have hm := (depth_mono (p:=p) hk s).trans (depth_incr K h)
  have hn := (depth_mono (p:=p) hl s).trans (depth_incr L h)
  have hb := box_rank (p:=p) _ _ _ (spill hm hn hv hx hy)
  rw [ledger _ _ _ hm,ledger _ _ _ hn] at hb
  unfold tally; linarith

end
end SlidingPencil
