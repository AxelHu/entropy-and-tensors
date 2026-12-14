import CountableCorner.Label
import CountableCorner.Trace
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Infinitely many disjoint square-zero patches cannot be hidden
in a countable label. -/
namespace CountableCorner.Dust
open LayerCriterion Submodule Filter
noncomputable section
variable {R : Type*} [CommRing R] (e a : ℕ → R)

def rows (n : ℕ) := e n • gen R 0 - a n • gen R (n+1)

abbrev F := ℕ →₀ R
abbrev A := Label (rows e a)
abbrev Form := Bi R (F (R := R)) (A e a)

lemma bind (n : ℕ) :
    q (rows e a) (e n • gen R 0) = q (rows e a) (a n • gen R (n+1)) := by
  have h := q_rel (rows e a) n
  rw [rows,map_sub,sub_eq_zero] at h
  exact h

lemma low (d : ∀ n, e n * e n = e n) (z : ∀ n, a n * a n = 0)
    (U : Form e a) (h : Both (q (rows e a)) U) (n : ℕ) :
    e n • eval U (gen R 0) (gen R 0) = 0 := by
  calc
    _ = eval U (e n • gen R 0) (e n • gen R 0) := by
      rw [scale_left,scale_right,←mul_smul,d]
    _ = 0 := by
      rw [horizontal h (bind e a n),vertical h (bind e a n),scale_left,scale_right,
        ←mul_smul,z,zero_smul]

def silent : Ideal R where
  carrier := {u | ∀ᶠ n in atTop, u * a n = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y h k
    exact (h.and k).mono fun n w => by simp [add_mul,w.1,w.2]
  smul_mem' := by
    intro r x h
    exact h.mono fun n w => by simp [mul_assoc,w]

variable (d : ∀ n, e n * a n = a n) (j : ∀ i k, i ≠ k → e i * a k = 0)

def detector (n : ℕ) (i : ℕ) : R :=
  if i = 0 then a n else if i = n+1 then e n else 0

def probe (j : ∀ i k, i ≠ k → e i * a k = 0)
    (n : ℕ) : A e a →ₗ[R] R :=
  fromLabels (rows e a) (detector e a n) (by
    intro i
    simp only [rows,gen,map_smul,map_sub,Finsupp.linearCombination_single,
      one_mul,smul_eq_mul,sub_eq_zero,detector]
    by_cases h : i=n
    · subst i;simp [mul_comm]
    simp [h,j _ _ h])

def limit (j : ∀ i k, i ≠ k → e i * a k = 0) : A e a →ₗ[R] R ⧸ silent a :=
  fromLabels (rows e a) (fun i => if i = 0 then 1 else 0) (by
    intro n
    simp [rows,gen,Algebra.smul_def]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (eventually_gt_atTop n).mono fun i h => j n i (ne_of_lt h))

include j

lemma finite (x : A e a) :
    ∃ u : R, limit e a j x = Ideal.Quotient.mk (silent a) u ∧
      ∀ᶠ n in atTop, probe e a j n x = u * a n := by
  obtain ⟨y,rfl⟩ := (rel (rows e a)).mkQ_surjective x
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp⟩
  | add y w l r =>
    obtain ⟨u,h,k⟩ := l
    obtain ⟨v,t,s⟩ := r
    exact ⟨u+v,by rw [map_add,map_add,h,t,map_add],(k.and s).mono fun i h => by
      rw [map_add,map_add,h.1,h.2,add_mul]⟩
  | single i c =>
    have g : Finsupp.single i c = c • gen R i := by simp [gen]
    rw [g,map_smul]
    change ∃ u, limit e a j (c • v (rows e a) i) = _ ∧
      ∀ᶠ n in atTop, probe e a j n (c • v (rows e a) i) = u * a n
    by_cases h : i = 0
    · subst i
      exact ⟨c,by rw [map_smul,limit,fromLabels_val];simp [Algebra.smul_def],
        Eventually.of_forall (fun n => by rw [map_smul,probe,fromLabels_val];simp [detector])⟩
    exact ⟨0,by rw [map_smul,limit,fromLabels_val];simp [h],(eventually_gt_atTop i).mono fun n l => by
      rw [map_smul,probe,fromLabels_val];simp [detector,h,show i ≠ n+1 by omega]⟩

include d

lemma invisible (x : A e a) (h : ∀ i, e i • x = 0) : limit e a j x = 0 := by
  obtain ⟨u,w,l⟩ := finite e a j x
  rw [w]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact l.mono fun i t => by
    have y := congrArg (probe e a j i) (h i)
    rw [map_smul,map_zero,smul_eq_mul,t,mul_left_comm,d] at y
    exact y

theorem fails (k : ∀ n, e n * e n = e n) (z : ∀ n, a n * a n = 0)
    (u : ∀ n, a n ≠ 0) : ¬SplitImage (fun _ : Bool => q (rows e a)) := by
  intro h
  have t : Block (q (rows e a)) (limit e a j) (limit e a j) (PT (gen R 0) (gen R 0)) ⊥ := by
    intro U b i
    change limit e a j (eval U (gen R 0) (gen R 0)) * _ ∈ _
    rw [invisible _ _ d j _ (low _ _ k z U b),zero_mul]
    exact zero_mem _
  have w := necessary _ _ _ h t t
  change limit e a j (v (rows e a) 0) * limit e a j (v (rows e a) 0) ∈ _ at w
  simp only [limit,fromLabels_val,if_true,mul_one,Submodule.mem_bot] at w
  have l : (1:R) ∈ silent a :=
    Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_one];exact w)
  obtain ⟨i,hi⟩ := Filter.Eventually.exists (show ∀ᶠ i in atTop, (1:R)*a i=0 from l)
  exact u i (by simpa using hi)

end
end CountableCorner.Dust
