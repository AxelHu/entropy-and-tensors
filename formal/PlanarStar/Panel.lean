import PlanarStar.Raw
namespace PlanarStar
open Finset Matrix
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 1800

namespace Panel
variable (D : Panel)
lemma product (F : ℝ) (d : Vec 3) (z : Vec 2) (g : Vec 4) (i : Fin 10) :
    (∑ j : Fin 10, D.entry (perm i.val) (perm j.val) * vector F d z g j) =
    D.out (D.value F d) z g d i := by
  have vg : g (Fin.succ 2) = g 3 := by rfl
  have ve : Fin.cons (α := fun _ : Fin 4 => ℝ) F (fun j : Fin 3 => F+D.e (j.val+1)*d j) (2 : Fin 4) = F + D.e 2*d 1 := rfl
  have vf : Fin.cons (α := fun _ : Fin 4 => ℝ) F (fun j : Fin 3 => F+D.e (j.val+1)*d j) (3 : Fin 4) = F + D.e 3*d 2 := rfl
  fin_cases i <;> norm_num [Fin.sum_univ_succ, out, vector, entry, perm, first,second,
    third,fourth,value,sqr,cube,vg,ve,vf] <;> ring!

end Panel
end
end PlanarStar
