import WireMoments.Center
import WireMoments.Wings
import WireMoments.Detector
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The unconditional pentagon detector. The permutation tuple is
independent of the size of the cyclic alphabet it is tested on. -/
namespace WireMoments
open Labels

theorem stencils (n : ℕ) : Nonempty (Stencil (Slot n) n) := by
  obtain ⟨R,core,chain,tail,follow⟩ := center n
  obtain ⟨S,v,hs,south,ds⟩ := south_wing n
  obtain ⟨W,u,hw,west,dw⟩ := west_wing n
  have t : Triple (turn n) (a n) (b n) (c n) :=
    triple_of (distinct n) (fun _ _ => rfl)
  refine ⟨⟨Fintype.card_fin _,turn n,S,R,W,a n,b n,c n,A n,B n,C n,start n,
    abc n,t,core,straight n,straightA n,straightB n,straightC n,symbols n,
    chain,tail,follow,?_,?_,west,south,u,v,hw,hs⟩⟩
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    have s := ds j
    have w := dw j
    have a0 := loop_nd n 0 j
    have a1 := loop_nd n 1 j
    by_cases e : (n-j.val)%2 = 1
    · simp only [loop,e,if_true] at s w a1
      exact Or.inl ⟨triple_of a1 s,pair_of w⟩
    · have e0 : (n-j.val)%2=0 := by omega
      simp only [loop,e0,if_true] at s w a0
      exact Or.inr ⟨triple_of a0 w,pair_of s⟩
  · unfold start
    split
    · exact Or.inl ⟨Nat.even_iff.mpr (by assumption),rfl⟩
    · exact Or.inr ⟨Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp (by assumption)),rfl⟩

noncomputable def score {I : Type*} [Fintype I] [DecidableEq I]
    (T S R W : Equiv.Perm I) (k : ℕ) :=
  ∑ z : Spin I (Cyc k), inner ZMod.stdAddChar T S R W z

theorem single_level (n : ℕ) :
    ∃ T S R W : Equiv.Perm (Fin (3*n+5)), ∀ k, score T S R W k=0 ↔ n=k := by
  obtain ⟨p⟩ := stencils n
  refine ⟨p.T,p.S,p.R,p.W,fun k => p.exact_level k ZMod.stdAddChar ?_⟩
  intro x
  rw [← (ZMod.stdAddChar (N:=2^(k+1))).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff]

end WireMoments
