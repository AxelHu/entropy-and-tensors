import PolynomialSpectrum.Conditional
import PolynomialSpectrum.Energy

/-! A conditional phase is low-complexity at its own degree. -/
noncomputable section
namespace PolynomialSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal


variable {N d : ℕ} [NeZero N] {u : Ultrafilter ℕ} {X : ℕ → Type}
  [∀ n, AddCommGroup (X n)] [∀ n, Fintype (X n)]
  {Y : ℕ → Type} [∀ n, AddCommGroup (Y n)] [∀ n, Fintype (Y n)]

omit [∀ n, AddCommGroup (Y n)] in
lemma conditional_null (V : ∀ n, X n →+ X n) (P : ∀ n, X n × Y n → ZMod N)
    (h : Tendsto (fun n => bias ZMod.stdAddChar (pairDiff (P n))) u (𝓝 0)) :
    Rep N d u V (fun n x => 𝔼 y, ZMod.stdAddChar (P n (x,y))) := by
  apply Rep.null
  have hh := h.sqrt
  rw [Real.sqrt_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => Finset.expect_nonneg fun _ _ => norm_nonneg _) ?_
  intro n
  dsimp only
  rw [energy]
  exact Real.le_sqrt_of_sq_le (mean_sq_bound _)

lemma means_succ (h : Means N d u) (hi : Strong N d u) : Means N (d+1) u := by
  intro X Y _ _ _ _ V W P hp
  by_cases hs : Tendsto (fun n => bias ZMod.stdAddChar (pairDiff (P n))) u (𝓝 0)
  · exact conditional_null V P hs
  let U (n : ℕ) := (V n).prodMap ((W n).prodMap (W n))
  have hh (n : ℕ) : Good (U n) (d+1) (pairDiff (P n)) :=
    ((hp n).pull (W:=U n) (packHom (fun v => (v.1,v.2.1)) (fun _ _ => rfl))
      (fun _ => rfl)).sub
      ((hp n).pull (W:=U n) (packHom (fun v => (v.1,v.2.2)) (fun _ _ => rfl))
        (fun _ => rfl))
  obtain ⟨J,t,Q,θ,hQ,hr⟩ := hi U _ hh hs
  let j (n : ℕ) : X n × Y n →+ X n × Y n × Y n :=
    packHom (fun v => (v.1,v.2,0)) (fun _ _ => by simp)
  let k (n : ℕ) : X n →+ X n × Y n :=
    packHom (fun v => (v,0)) (fun _ _ => by simp)
  have hj (n : ℕ) (x : X n × Y n) :
      j n ((V n).prodMap (W n) x) = U n (j n x) :=
    Prod.ext rfl (Prod.ext rfl (map_zero (W n)).symm)
  have hk (n : ℕ) (x : X n) :
      k n (V n x) = (V n).prodMap (W n) (k n x) :=
    Prod.ext rfl (map_zero (W n)).symm
  have H := h.table V W (fun n v => Q n (j n v)) (fun n => (hQ n).pull (j n) (hj n))
    (fun z => ZMod.stdAddChar (θ z))
  have H' : Rep N (d+1) u V (fun n x => 𝔼 y, ZMod.stdAddChar (θ (Q n (j n (x,y))))) := by
    obtain ⟨I,t,R,φ,hR,he⟩ := H
    exact ⟨I,t,R,φ,fun n => (hR n).raise,he⟩
  refine (H'.phase (P:=fun n x => P n (x,0)) (fun n => (hp n).pull (k n) (hk n))).congr ?_
  filter_upwards [hr] with n hn
  intro x
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro y _
  rw [←AddChar.map_add_eq_mul,←hn]
  change ZMod.stdAddChar (P n (x,y) - P n (x,0) + P n (x,0)) = _
  rw [sub_add_cancel]

end PolynomialSpectrum
