import TwinFiltration.Trap

/-! Sweep any prescribed list of tests. Each layer need only be
paid for to the extent that it reduces a common guard. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable [Finite X]

lemma sweep_aux (hp : p.Prime) {A B R : Submodule ℤ X} {n : ℕ}
    (j : ℕ) (E : ℕ → Submodule ℤ X) (k : ℕ → ℕ)
    (ha : A ≤ R) (hR : ∀ i, R ≤ depth p (k i) B)
    (hB : ∀ i, ∀ x ∈ B, p^n • x ∈ (E i ⊓ A : Submodule ℤ X).map (scale p (k i)))
    (N : ℕ) :
    ∃ K ≤ B, ∃ D, A ≤ D ∧ D ≤ R ∧
      ((j:ℝ)+1) * (cod p K - cod p B) ≤ n * (cod p D - cod p R) ∧
      (∀ x ∈ R, (∀ i < N, x ∈ E i ⊓ depth p (k i) K) → x ∈ D) ∧
      ∀ i < N, ∀ x ∈ R, (∀ l ≤ i, x ∈ E l ⊓ depth p (k l) K) →
        p^j • x ∈ A ⊔ E i ⊓ depth p (k i) ⊥ := by
  induction N with
  | zero =>
    refine ⟨B,le_rfl,R,ha,le_rfl,by simp,fun _ hx _ => hx,?_⟩
    intro i hi;omega
  | succ N ih =>
    obtain ⟨K,hk,D,hd,dr,cK,prev,good⟩ := ih
    let L := A ⊔ E N ⊓ depth p (k N) ⊥
    obtain ⟨M,md,hm,ml,cM⟩ := trim hp D L j
    have am : A ≤ M := (le_inf hd le_sup_left).trans hm
    have ht : E N ⊓ D ⊓ depth p (k N) ⊥ ≤ M := by
      intro x hx
      exact hm ⟨hx.1.2,Submodule.mem_sup_right ⟨hx.1.1,hx.2⟩⟩
    have hn : ∀ x ∈ B, p^n • x ∈ (E N ⊓ M : Submodule ℤ X).map (scale p (k N)) :=
      fun x hx => Submodule.map_mono (inf_le_inf_left _ am) (hB N x hx)
    obtain ⟨P,hp',hs,cP⟩ := trap hp md (md.trans (dr.trans (hR N))) ht hn
    have aux : ∀ x ∈ R, (∀ i ≤ N, x ∈ E i ⊓ depth p (k i) (K ⊓ P)) → x ∈ M := by
      intro x hx hx'
      have dx : x ∈ D := prev x hx (fun i hi =>
        ⟨(hx' i hi.le).1,depth_mono inf_le_left _ (hx' i hi.le).2⟩)
      exact hs ⟨⟨(hx' N le_rfl).1,dx⟩,depth_mono inf_le_right _ (hx' N le_rfl).2⟩
    refine ⟨K ⊓ P,inf_le_left.trans hk,M,am,md.trans dr,?_,
      fun x hx h => aux x hx (fun i hi => h i (Nat.lt_succ_of_le hi)),?_⟩
    · have a := mul_le_mul_of_nonneg_left (cod_mod (p:=p) hk hp')
        (show 0 ≤ (j:ℝ)+1 by positivity)
      have b := mul_le_mul_of_nonneg_left cP (show 0 ≤ (j:ℝ)+1 by positivity)
      have c := mul_le_mul_of_nonneg_left cM (Nat.cast_nonneg n)
      linarith
    intro i hi x hx h
    by_cases ei : i = N
    · subst i;exact ml (aux x hx h)
    · exact good i (by omega) x hx (fun l hl =>
        ⟨(h l hl).1,depth_mono inf_le_left _ (h l hl).2⟩)

lemma sweep (hp : p.Prime) {A B R : Submodule ℤ X} {n : ℕ}
    (j : ℕ) (E : ℕ → Submodule ℤ X) (k : ℕ → ℕ)
    (ha : A ≤ R) (hR : ∀ i, R ≤ depth p (k i) B)
    (hB : ∀ i, ∀ x ∈ B, p^n • x ∈ (E i ⊓ A : Submodule ℤ X).map (scale p (k i)))
    (N : ℕ) :
    ∃ K ≤ B, ((j:ℝ)+1) * (cod p K - cod p B) ≤ n * (cod p A - cod p R) ∧
      ∀ i ≤ N, ∀ x ∈ R, (∀ l ≤ i, x ∈ E l ⊓ depth p (k l) K) →
        p^j • x ∈ A ⊔ E i ⊓ depth p (k i) ⊥ := by
  obtain ⟨K,hk,D,hd,_,cK,_,h⟩ := sweep_aux hp j E k ha hR hB (N+1)
  exact ⟨K,hk,cK.trans (mul_le_mul_of_nonneg_left (sub_le_sub
    (cod_anti hd) le_rfl) (Nat.cast_nonneg n)),fun i hi => h i (Nat.lt_succ_of_le hi)⟩

end
end TwinFiltration
