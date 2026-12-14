import CommutingGraph.Quotient

/-! Joint profiles. All finite simple graphs and finite groups are bundled without choosing labels. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

structure Test where
  V : Type
  decV : DecidableEq V
  finV : Fintype V
  E : Finset (V × V)
  he : E.Nonempty
  hs : Simple E
  hc : Covered E

attribute [instance] Test.decV Test.finV

def Test.v (T : Test) : ℕ := Fintype.card T.V

def Test.e (T : Test) : ℕ := T.E.card

lemma Test.v_pos (T : Test) : 0 < T.v := by
  obtain ⟨a,_⟩ := T.he
  exact Fintype.card_pos_iff.mpr ⟨a.1⟩

lemma Test.e_pos (T : Test) : 0 < T.e := Finset.card_pos.mpr T.he

structure FG where
  G : Type
  grp : Group G
  fin : Fintype G

attribute [instance] FG.grp FG.fin

def bundle (G : Type) [Group G] [Fintype G] : FG := ⟨G,inferInstance,inferInstance⟩

abbrev Profile := Test → ℝ

def FG.profile (A : FG) (T : Test) : ℝ := density A.G T.E

def scale (m n : ℕ) (w : Profile) (T : Test) : ℝ :=
  w T / ((m:ℝ)^T.v * (n:ℝ)^T.e)

def FG.law (A : FG) (m n : ℕ) : Profile := scale m n A.profile

def actual : Set Profile := Set.range FG.profile

def models : Set Profile := {w | ∃ (A : FG) (m n : ℕ), 0 < m ∧ 0 < n ∧ A.law m n = w}

lemma scale_id (w : Profile) : scale 1 1 w = w := by ext;simp [scale]

lemma scale_mul (m n r s : ℕ) (w : Profile) :
    scale m n (scale r s w) = scale (m*r) (n*s) w := by
  ext
  simp only [scale,div_div,Nat.cast_mul,mul_pow]
  ring

lemma density_pos (T : Test) (H : Type*) [Group H] [Fintype H] : 0 < density H T.E := by
  refine expect_strict (fun _ => by split <;> simp) (i:=1) ?_
  simp [holds]

lemma density_le_one (T : Test) (H : Type*) [Group H] [Fintype H] : density H T.E ≤ 1 :=
  Finset.expect_le Finset.univ_nonempty fun _ _ => by split <;> simp

lemma FG.positive (A : FG) (T : Test) : 0 < A.profile T := density_pos _ _

lemma FG.bounded (A : FG) (T : Test) : A.profile T ≤ 1 := density_le_one _ _

lemma law_pos (A : FG) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (T : Test) :
    0 < A.law m n T := div_pos (A.positive _) (by positivity)

lemma model_pos {w : Profile} (hw : w ∈ models) (T : Test) : 0 < w T := by
  obtain ⟨A,m,n,hm,hn,rfl⟩ := hw
  exact law_pos _ hm hn _

end CommutingGraph
