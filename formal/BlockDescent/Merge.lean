import BlockDescent.Wheel
import BlockDescent.Bipart

/-! Cofinite success is closed under finite conjunction of stable demands. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
  {p q n r m : ℕ}

def wide (p n L : ℕ) : Fin (p*(n*L)) ≃ Fin L × Fin (p*n) :=
  Fintype.equivOfCardEq (by simp; ring)

def merge (w v : Board H p q n) (B L : ℕ) : Board H p q (n*L) :=
  fun j i => wheel L B.factorial w v (wide q n L j) (wide p n L i)

lemma flip_merge (w v : Board H p q n) (B L : ℕ) :
    flip (merge w v B L) = merge (p:=q) (q:=p) (flip w) (flip v) B L := by
  ext i j
  exact congrFun (congrFun (flip_wheel (L:=L) (D:=B.factorial) w v) (wide p n L i)) (wide q n L j)

abbrev Law (H : Type*) (p q : ℕ) := ∀ n, Board H p q n → Prop

structure Uniform (P : Law H p q) : Prop where
  add : ∀ {n r} (w : Board H p q n) (v : Board H p q r), P n w → P r v → P (n+r) (pile w v)
  grow : ∀ {n} (w v : Board H p q n), P n w ∨ P n v →
    ∃ b : ℕ, ∀ B ≥ b, ∀ L : ℕ, 2*B.factorial < L → P (n*L) (merge w v B L)

def Attain (P : Law H p q) := ∃ b : ℕ, ∀ n ≥ b, ∃ w : Board H p q n, P n w

lemma uniform_solves (p q : ℕ) [Finite A] (F : Probe H A C) :
    Uniform (H:=H) (p:=p) (q:=q) (fun _ w => Solves F w) := by
  refine ⟨fun _ _ hw hv => hw.pile hv,?_⟩
  intro n w v h
  refine ⟨Nat.card (Fin (p*n) → A),fun B large L len => ?_⟩
  exact (wheel_solves (F:=F) (w:=w) (v:=v) large len h).change (wide p n L) (wide q n L)

lemma pack (hn : 0 < n) (A B : ℕ) : ∃ r : ℕ, ∀ N ≥ r,
    ∃ a b : ℕ, A ≤ a ∧ B ≤ b ∧ n*a + (n+1)*b = N := by
  let E := n*A+(n+1)*B
  refine ⟨E+n*n,fun N h => ?_⟩
  let M := N-E
  have hm : n ≤ M/n := (Nat.le_div_iff_mul_le hn).mpr (by unfold M; omega)
  have rem : M%n ≤ M/n := (Nat.mod_lt M hn).le.trans hm
  refine ⟨A+(M/n-M%n),B+M%n,by omega,by omega,?_⟩
  calc
    _ = E + (n*(M/n-M%n) + n*(M%n) + M%n) := by unfold E; ring
    _ = E + M := by rw [←mul_add,Nat.sub_add_cancel rem,Nat.div_add_mod]
    _ = N := by unfold M; omega

lemma combine {P Q : Law H p q} (hP : Uniform P) (hQ : Uniform Q)
    (a : Attain P) (b : Attain Q) : Attain (H:=H) (p:=p) (q:=q)
      (fun n w => P n w ∧ Q n w) := by
  obtain ⟨d,hd⟩ := a
  obtain ⟨e,he⟩ := b
  have both (n : ℕ) (hn : d+e < n) : ∃ t : ℕ, ∀ L ≥ t,
      ∃ w : Board H p q (n*L), P _ w ∧ Q _ w := by
    obtain ⟨w,hw⟩ := hd n (by omega)
    obtain ⟨v,hv⟩ := he n (by omega)
    obtain ⟨c,hc⟩ := hP.grow w v (Or.inl hw)
    obtain ⟨f,hf⟩ := hQ.grow w v (Or.inr hv)
    let B := c+f
    exact ⟨2*B.factorial+1,fun L h =>
      ⟨_,hc B (by unfold B; omega) L h,hf B (by unfold B; omega) L h⟩⟩
  let n := d+e+1
  obtain ⟨A,hA⟩ := both n (by unfold n; omega)
  obtain ⟨B,hB⟩ := both (n+1) (by unfold n; omega)
  obtain ⟨r,hr⟩ := pack (by unfold n; omega : 0 < n) A B
  refine ⟨r,fun N hN => ?_⟩
  obtain ⟨x,y,hx,hy,rfl⟩ := hr N hN
  obtain ⟨w,wP,wQ⟩ := hA x hx
  obtain ⟨v,vP,vQ⟩ := hB y hy
  exact ⟨_,hP.add w v wP vP,hQ.add w v wQ vQ⟩

end
end BlockDescent
