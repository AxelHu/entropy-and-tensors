import CyclicCovers.Staircase
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity

/-! The symmetric multipartite cover bound is asymptotically sharp even
for a free cyclic action. This includes Klyachko--Terekhov, Section 4. -/
namespace CyclicCovers
open Finset
variable {d n N : ℕ} [NeZero N]

def Optimal (H : (Fin d → Fin n × ZMod N) → Prop)
    (C : Fin d → Finset (Fin n × ZMod N)) : Prop :=
  Hits H C ∧ ∀ D, Hits H D → cost C ≤ cost D

def OptimalInv (H : (Fin d → Fin n × ZMod N) → Prop)
    (C : Fin d → Finset (Fin n × ZMod N)) : Prop :=
  Hits H C ∧ Invariant C ∧ ∀ D, Hits H D → Invariant D → cost C ≤ cost D

lemma minimum (hd : 0 < d) (H : (Fin d → Fin n × ZMod N) → Prop) :
    ∃ C D, Optimal H C ∧ OptimalInv H D := by
  classical
  let A := fun _ : Fin d => (univ : Finset (Fin n × ZMod N))
  have h : Hits H A := fun _ _ => ⟨⟨0,hd⟩,mem_univ _⟩
  have i : Invariant A := fun _ _ _ _ _ => mem_univ _
  obtain ⟨C,hc,mc⟩ := exists_min_image (univ.filter (Hits H)) cost
    ⟨A,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨D,hd',md⟩ := exists_min_image (univ.filter (fun B => Hits H B ∧ Invariant B)) cost
    ⟨A,mem_filter.mpr ⟨mem_univ _,h,i⟩⟩
  exact ⟨C,D,⟨(mem_filter.mp hc).2,fun _ hk => mc _ (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩,
    (mem_filter.mp hd').2.1,(mem_filter.mp hd').2.2,
    fun _ hk hi => md _ (mem_filter.mpr ⟨mem_univ _,hk,hi⟩)⟩

omit [NeZero N] in
lemma positive {H : (Fin d → Fin n × ZMod N) → Prop}
    {C D} (hc : Optimal H C) (hd : OptimalInv H D) (h : 0 < cost D) :
    0 < cost C := by
  by_contra! hn
  have he : ∀ i, C i = ∅ := fun i => card_eq_zero.mp
    (Nat.eq_zero_of_le_zero ((part_cost' i).trans hn))
  have hi : Invariant C := fun i _ _ _ hy => by rw [he] at hy; simp at hy
  exact h.not_ge ((hd.2.2 C hc.1 hi).trans hn)
where
  part_cost' (i : Fin d) : (C i).card ≤ cost C :=
    single_le_sum (f := fun j => (C j).card) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem family (hd : 2 ≤ d) (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (H : (Fin d → Fin n × ZMod (d*m)) → Prop), ∃ C D,
      Closed H ∧ Optimal H C ∧ OptimalInv H D ∧ 0 < cost C ∧
        cost C ≤ d*m*(2*m+1) ∧ (d*m+1)*(d*m) ≤ cost D := by
  have hdm : 0 < d*m := Nat.mul_pos (by omega) hm
  letI : NeZero (d*m) := ⟨hdm.ne'⟩
  let n := d*(2*m)+1
  have hL : 2*m ≤ d*m := Nat.mul_le_mul_right _ hd
  have hn : 2*m ≤ n := by unfold n; nlinarith
  obtain ⟨h,⟨X,hX,hp⟩,hmn⟩ := example_family d n (2*m) (d*m)
    (Nat.lt_succ_self _) hL hn
  obtain ⟨C,D,hc,hd'⟩ := minimum (by omega : 0 < d) (graph (2*m) (d*m) (n := n))
  have hD : (d*m+1)*(d*m) ≤ cost D := by
    have := hmn D hd'.2.1 hd'.1
    nlinarith
  have hC := positive hc hd' (lt_of_lt_of_le (by positivity) hD)
  exact ⟨n,_,C,D,h,hc,hd',hC,le_trans (hc.2 _ hX) (by nlinarith),hD⟩

theorem sharp (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N n : ℕ) (H : (Fin d → Fin n × ZMod N) → Prop), ∃ C D,
      0 < N ∧ Closed H ∧ Optimal H C ∧ OptimalInv H D ∧ 0 < cost C ∧
      (cost D : ℝ) / cost C > (d : ℝ)/2 - ε := by
  have h : 0 < d := by omega
  obtain ⟨m,hm⟩ := exists_nat_gt ((d:ℝ)/(4*ε))
  have hm' : 0 < m := by
    have h0 : (0:ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast h0
  obtain ⟨n,H,C,D,he,hc,hd',cp,c,d'⟩ := family hd m hm'
  refine ⟨d*m,n,H,C,D,Nat.mul_pos h hm',he,hc,hd',cp,?_⟩
  have ec : (cost C : ℝ) ≤ d*(m:ℝ)*(2*m+1) := by exact_mod_cast c
  have ed : (d*(m:ℝ)+1)*(d*m) ≤ (cost D : ℝ) := by exact_mod_cast d'
  have g : (d:ℝ) < (m:ℝ)*(4*ε) := (div_lt_iff₀ (by positivity)).mp hm
  have gg : (d:ℝ)/2 - ε < ((d:ℝ)*m+1)/(2*m+1) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  refine gg.trans_le ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left ec (by positivity)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ed (by positivity))

theorem tripartite {ε : ℝ} (hε : 0 < ε) :
    ∃ (N n : ℕ) (H : (Fin 3 → Fin n × ZMod N) → Prop), ∃ C D,
      0 < N ∧ Closed H ∧ Optimal H C ∧ OptimalInv H D ∧ 0 < cost C ∧
      (cost D : ℝ) / cost C > 3/2 - ε := by
  simpa using sharp (by decide : 2 ≤ 3) hε

end CyclicCovers
