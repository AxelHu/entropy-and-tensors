import ParabolicLayers.Words
import ParabolicLayers.Law

/-! Word sums for the stationary law. A common tail is used in every summand. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

variable {n : ℕ}

lemma word_sum (n : ℕ) (S : Set Plane) (hS : MeasurableSet S) :
    ∑ w : Word n, μ.real (act w ⁻¹' S) = 8^n * μ.real S := by
  induction n generalizing S with
  | zero =>
    have hh (w : Word 0) : act w = id := by funext p; simp [act]
    simp [Word,hh]
  | succ n ih =>
    rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Digit)),Fintype.sum_prod_type]
    have he (d : Digit) (w : Word n) :
        act (Fin.cons d w) ⁻¹' S = act w ⁻¹' (branch d ⁻¹' S) := by
      ext p
      simp only [Set.mem_preimage,act,List.ofFn_cons,List.foldr_cons]
    calc
      _ = ∑ d, (8:ℝ)^n * μ.real (branch d ⁻¹' S) := by
          apply sum_congr rfl
          intro d _
          rw [←ih _ ((branch_cont d).measurable hS)]
          apply sum_congr rfl
          intro w _
          change μ.real (act (Fin.cons d w) ⁻¹' S) = _
          rw [he]
      _ = _ := by rw [←mul_sum,branch_sum S hS,pow_succ,mul_assoc]

lemma zip_equiv (n : ℕ) : ∃ e : (Bits n × Bits n × Bits n) ≃ Word n,
    ∀ i j k, e (i,j,k) = zip i j k := by
  let f : Word n → Bits n × Bits n × Bits n :=
    fun w => ((fun l => (w l).1),(fun l => (w l).2.1),(fun l => (w l).2.2))
  exact ⟨⟨fun x => zip x.1 x.2.1 x.2.2,f,fun _ => rfl,fun _ => rfl⟩,fun _ _ _ => rfl⟩

lemma split_sum (n : ℕ) (S : Set Plane) (hS : MeasurableSet S) :
    ∑ j : Bits (n+n), ∑ k' : Bits n, ∑ x : Bits (n+n) × Bits n,
      μ.real (act (zip x.1 j (Fin.append x.2 k')) ⁻¹' S)
      = 8^(n+n) * μ.real S := by
  obtain ⟨e,he⟩ := zip_equiv (n+n)
  rw [←word_sum _ S hS,←Equiv.sum_comp e,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,he]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    ∑ k, μ.real (act (zip i j k) ⁻¹' S))]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←Equiv.sum_comp (Fin.appendEquiv n n),Fintype.sum_prod_type,sum_comm]
  rfl

lemma card_bits (n : ℕ) : Fintype.card (Bits n) = 2^n := by
  simp [Bits]

end ParabolicLayers
