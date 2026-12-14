import CountableCorner.Label
import CountableCorner.Trace

/-! A cyclic direct limit witnesses all nonprincipal maximal ideals
in the local chain-ring case. Everything is tested before localization. -/
namespace CountableCorner.Ladder
open LayerCriterion Submodule
noncomputable section
variable {R : Type*} [CommRing R] (r a : ℕ → R)

def c (i : ℕ) := a i * r (i+1)
def rows (i : ℕ) := gen R i - c r a i • gen R (i+1)
def t : ℕ → R
| 0 => 1
| i+1 => t i * c r a i

abbrev e (i : ℕ) := v (rows r a) i

lemma advance (i : ℕ) : e r a i = c r a i • e r a (i+1) := by
  have h := q_rel (rows r a) i
  rw [rows,map_sub,map_smul,sub_eq_zero] at h
  exact h

lemma relation (i : ℕ) : e r a 0 = t r a i • e r a i := by
  induction i with
  | zero => simp [t]
  | succ i ih => rw [ih,advance _ _ i,t,mul_smul]

abbrev Form := Bi R (ℕ →₀ R) (Label (rows r a))

lemma paired (U : Form r a) (h : Both (q (rows r a)) U) (i : ℕ) :
    eval U (gen R 0) (gen R 0) =
      (t r a i)^2 • eval U (gen R i) (gen R i) := by
  have d : q (rows r a) (gen R 0) = q (rows r a) (t r a i • gen R i) := by
    rw [map_smul]
    exact relation r a i
  rw [horizontal h d,vertical h d,scale_left,scale_right,pow_two,mul_smul]

variable (L : ∀ i, r i = a i * r (i+1)^2)

def value (L : ∀ i, r i = a i * r (i+1)^2) : Label (rows r a) →ₗ[R] R :=
  fromLabels (rows r a) r (by
    intro i
    simp only [rows,c,map_sub,map_smul,gen,Finsupp.linearCombination_single,smul_eq_mul,one_mul]
    rw [L i,pow_two,mul_assoc,sub_self])

include L

lemma product (i : ℕ) : t r a i * r i = r 0 := by
  induction i with
  | zero => simp [t]
  | succ i ih => rw [t,mul_assoc,c,mul_assoc,←pow_two,←L i,ih]

lemma square (i : ℕ) : t r a (i+1)^2 * r i = a i * (r 0)^2 := by
  calc
    _ = a i * (t r a i * (a i * r (i+1)^2)) * (t r a i * r i) := by
      rw [t,c];ring
    _ = _ := by rw [←L i,product r a L,mul_assoc,←pow_two]

def stop (s : R) (m : Ideal R) :=
  Submodule.map (LinearMap.mulRight R s) m

lemma obstruct (m : Ideal R) (n : ∀ i, a i ∈ m) :
    Block (q (rows r a)) (value r a L) (value r a L) (PT (gen R 0) (gen R 0))
      (stop (r 0 ^ 2) m) := by
  intro U h i
  let y := eval U (gen R (i+1)) (gen R (i+1))
  change value r a L (eval U _ _) * value r a L (v _ i) ∈ _
  rw [paired _ _ U h (i+1),map_smul,smul_eq_mul]
  change (t r a (i+1))^2 * value r a L y * value r a L (v _ i) ∈ _
  have e : value r a L (v (rows r a) i) = r i := fromLabels_val _ _ _ _
  rw [e,mul_right_comm,square r a L]
  exact ⟨_,m.mul_mem_right _ (n i),show a i * value r a L y * _ = _ by rw [mul_right_comm]⟩

theorem fails (m : Ideal R) (hm : m.IsPrime) (n : ∀ i, a i ∈ m)
    (d : ∀ s ∉ m, s * r 0^2 ≠ 0) :
    ¬ SplitImage (fun _ : Bool => q (rows r a)) := by
  intro h
  have u := obstruct r a L m n
  have z := necessary _ _ _ h u u
  have e : value r a L (v (rows r a) 0) = r 0 := fromLabels_val _ _ _ _
  change value r a L (v _ 0) * value r a L (v _ 0) ∈ _ at z
  rw [e,←pow_two] at z
  obtain ⟨x,hx,g⟩ := z
  exact d (1-x) (fun l => hm.one_notMem (by simpa using m.add_mem l hx))
    (by rw [sub_mul,one_mul,sub_eq_zero];exact g.symm)

end
end CountableCorner.Ladder
