import LocalTriple.Main
import LocalTriple.Cyclic
import LocalTriple.List

/-!
# Local triangle counts and the Ingleton inequality

* `LocalTriple.ingleton_of_dense` and `LocalTriple.ingleton_of_pair`
  test three intersections inside the first entry.
* `LocalTriple.abelian_first` and `LocalTriple.abelian_second`
  exclude offenders with an abelian first or second entry.
* `LocalTriple.Model.cyclic_offender` gives a symmetric group family
  with a cyclic third entry, starting in degree seven.
* `LocalTriple.possible_iff_wide`, `LocalTriple.possible_iff_not_blocked`
  and `LocalTriple.possible_iff_not_exceptional` give three equivalent
  classifications of the finite groups that occur as the third entry.
-/
