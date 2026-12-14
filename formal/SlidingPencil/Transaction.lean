import SlidingPencil.Pivot
import SlidingPencil.Profile

/-! A whole pivot is paid from the projected dimension lost between its two ends. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable [Finite X] [Finite Y] [Finite W] [IsAddCyclic W]
  {K V : Submodule ℤ X} {L U : Submodule ℤ Y} {s n k h : ℕ}

lemma transaction (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (D : Pair X Y W)
    (hk : K ≤ V) (hl : L ≤ U)
    (hv : ∀ x ∈ V, ∀ y ∈ U, p^s • D x y = 0)
    (hB : 2*(cod p V + cod p U) < 2^h) (hn : s + k*h ≤ n)
    (J : Finset ℕ) (hj : ∀ t ∈ J, s + k*h ≤ t ∧ t ≤ n) :
    ∃ K' ≤ K, ∃ L' ≤ L,
      k * (cod p K' + cod p L' - (cod p K + cod p L)) ≤
        2*((s+n:ℕ):ℝ) * (tally p V U K' L' s - tally p V U K L n) ∧
      ∀ A : Pair X Y W, profile p J K L D + 2 * profile p J K' L' A ≤
        profile p J K L A + profile p J K L (A + D) := by
  let F := depth p n K
  let G := depth p n L
  let A := block (p^s • D) F G
  let B := block (p^s • D.flip) G F
  have h₁ : cod p A.ker ≤ cod p V + cod p U := by
    have hb := box_rank (p:=p) (V.comap F.subtype) (U.comap G.subtype) A
      (fun x hx y hy => hv _ hx _ hy)
    rw [cod_inside,cod_inside] at hb
    linarith [cod_inf (p:=p) F V,cod_inf (p:=p) G U]
  have h₂ : cod p B.ker ≤ cod p V + cod p U := by
    have hb := box_rank (p:=p) (U.comap G.subtype) (V.comap F.subtype) B
      (fun x hx y hy => hv _ hy _ hx)
    rw [cod_inside,cod_inside] at hb
    linarith [cod_inf (p:=p) F V,cod_inf (p:=p) G U]
  obtain ⟨q,hq,c⟩ := joint_rate hp (in_block hX F) (in_block hY G) A.ker B.ker k h (by linarith)
  obtain ⟨L',hL,cL,l⟩ := one_side hp hX D hk hl hv n q
  obtain ⟨K',hK,cK,r⟩ := one_side hp hY D.flip hl hk (fun y hy x hx => hv x hx y hy) n q
  have hs : s+q ≤ n := by omega
  refine ⟨K',hK,L',hL,?_,profile_halve hK hL J
    (fun t ht x hx y hy => r t (by have := hj _ ht;omega) (hj _ ht).2 x hx y
      (depth_incr L (hj _ ht).2 hy))
    (fun t ht y hy x hx => l t (by have := hj _ ht;omega) (hj _ ht).2 y hy x
      (depth_incr K (hj _ ht).2 hx))⟩
  have hs' := show s ≤ s + q by omega
  have hx : ∀ x ∈ depth p s K', ∀ y ∈ G, (p^(s+q) • D) x y = 0 :=
    fun x hu y hw => r _ le_rfl hs x (depth_incr K' hs' hu) y hw
  have hy : ∀ y ∈ depth p s L', ∀ x ∈ F, (p^(s+q) • D) x y = 0 :=
    fun y hw x hu => l _ le_rfl hs y (depth_incr L' hs' hw) x hu
  have hz : ∀ x ∈ V, ∀ y ∈ U, (p^(s+q) • D) x y = 0 := by
    intro x hx' y hy'
    change p^(s+q) • D x y = 0
    rw [pow_add,mul_comm,mul_smul,hv _ hx' _ hy',smul_zero]
  have bA := tally_rank (show s ≤ n by omega) hK hL hz hx hy
  have bB := tally_rank (D:=(p^(s+q) • D.flip)) (show s ≤ n by omega) hL hK
    (V:=U) (U:=V) (fun y hy' x hx' => hz _ hx' _ hy') hy hx
  have eA : block (p^(s+q) • D) F G = p^q • A := by
    rw [pow_add,mul_comm,mul_smul,block_smul]
  have eB : block (p^(s+q) • D.flip) G F = p^q • B := by
    rw [pow_add,mul_comm,mul_smul,block_smul]
  rw [show depth p n K = F from rfl,show depth p n L = G from rfl,eA,ker_smul] at bA
  rw [show depth p n K = F from rfl,show depth p n L = G from rfl,eB,ker_smul] at bB
  let z := tally p V U K' L' s - tally p V U K L n
  have hb : (k:ℝ) * (dropP p (depth p q A.ker) + dropP p (depth p q B.ker)) ≤ 2*z := by
    apply c.trans
    unfold z tally
    unfold tally at bA bB; linarith
  have hc : cod p K' + cod p L' - (cod p K + cod p L) ≤
      ((s+n:ℕ):ℝ) * (dropP p (depth p q A.ker) + dropP p (depth p q B.ker)) := by
    unfold A B F G; linarith
  apply le_trans (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg k))
  rw [mul_left_comm, mul_comm (2:ℝ) ((s+n:ℕ):ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end
end SlidingPencil
