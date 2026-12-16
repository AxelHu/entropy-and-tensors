import ParabolicLayers.Numerals

/-! Closed affine formulae for all words, including the power- and slope-dependent parts. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

variable {n m : ℕ}

abbrev Word (n : ℕ) := Fin n → Digit

def zip (i j k : Bits n) : Word n := fun l => (i l,j l,k l)

def act (w : Word n) (p : Plane) := (List.ofFn w).foldr branch p

def X (i j : Bits n) : ℝ := ((label 2 i : ℝ) + Real.sqrt 2 * (label 2 j : ℝ))/(5*2^n)
def Z (k : Bits n) : ℝ := 4*(label 4 k : ℝ)/(10*4^n)

lemma act_cont (w : Word n) : Continuous (act w) := by
  induction n with
  | zero => simpa [act] using (continuous_id : Continuous (id : Plane → Plane))
  | succ n ih =>
    unfold act
    rw [List.ofFn_succ]
    exact (branch_cont (w 0)).comp (ih (fun i => w i.succ))

lemma act_append (w : Word m) (w' : Word n) (p : Plane) :
    act (Fin.append w w') p = act w (act w' p) := by
  rw [act,List.ofFn_fin_append,List.foldr_append]
  rfl

lemma zip_append (i j k : Bits m) (i' j' k' : Bits n) :
    zip (Fin.append i i') (Fin.append j j') (Fin.append k k') =
      Fin.append (zip i j k) (zip i' j' k') := by
  funext l
  refine Fin.addCases (fun t => ?_) (fun t => ?_) l <;>
    simp [zip,Fin.append]

lemma digit_formula (a : ℤ) (w : Bits (n+1)) :
    (label a w : ℝ) = bit (w 0)*(a:ℝ)^n + (label a (fun l => w l.succ) : ℝ) := by
  rw [label]
  cases w 0 <;> simp [bit]

lemma X_head (i j : Bits (n+1)) (k : Bool) :
    X i j = X (fun l => i l.succ) (fun l => j l.succ)/2 + u (i 0,j 0,k) := by
  simp only [X,u,digit_formula,Int.cast_ofNat,pow_succ]
  field_simp
  ring

lemma Z_head (k : Bits (n+1)) (i j : Bool) :
    Z k = Z (fun l => k l.succ)/4 + v (i,j,k 0) := by
  simp only [Z,v,digit_formula,Int.cast_ofNat,pow_succ]
  field_simp
  ring

lemma act_zip (i j k : Bits n) (p : Plane) :
    act (zip i j k) p =
      bend (p.1/2^n + X i j, (straight p).2/4^n + Z k) := by
  induction n with
  | zero => simp [act,X,Z,label,straight,bend]
  | succ n ih =>
    have he : act (zip i j k) p = branch (i 0,j 0,k 0)
        (act (zip (fun l => i l.succ) (fun l => j l.succ) (fun l => k l.succ)) p) := by
      simp only [act,List.ofFn_succ,List.foldr_cons]
      rfl
    rw [he,ih,branch_bend,X_head _ _ (k 0),Z_head _ (i 0) (j 0)]
    congr 1
    ext <;> dsimp <;> rw [pow_succ] <;> ring

lemma act_word (w : Word n) (p : Plane) :
    act w p = bend (p.1/2^n + X (fun l => (w l).1) (fun l => (w l).2.1),
      (straight p).2/4^n + Z (fun l => (w l).2.2)) :=
  act_zip _ _ _ _

lemma x_add (i j : Bits m) (i' j' : Bits n) :
    X (Fin.append i i') (Fin.append j j') = X i' j'/2^m + X i j := by
  let k : Bits m := fun _ => false
  let k' : Bits n := fun _ => false
  have h := act_append (zip i j k) (zip i' j' k') 0
  rw [←zip_append,act_zip,act_zip,act_zip] at h
  simpa only [bend,Prod.fst_zero,zero_div,zero_add] using congrArg Prod.fst h

lemma z_add (k : Bits m) (k' : Bits n) :
    Z (Fin.append k k') = Z k'/4^m + Z k := by
  have h := act_append (zip k k k) (zip k' k' k') 0
  rw [←zip_append,act_zip,act_zip,act_zip,straight_bend] at h
  have h' := congrArg (fun z => (straight z).2) h
  simp [straight_bend,show straight 0 = 0 by simp [straight]] at h'
  exact h'

end ParabolicLayers
