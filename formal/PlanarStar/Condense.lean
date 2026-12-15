import PlanarStar.Polynomial

/-! Exact, checked integer fraction-free elimination. -/

namespace PlanarStar
abbrev ZArray := Nat → Nat → Int
def condense (m : ZArray) (i j : Nat) : Int :=
 m 0 0 * m (i+1) (j+1) - m (i+1) 0 * m 0 (j+1)
def rowOK (m : ZArray) (p : Int) (i : Nat) : Nat → Bool
 | 0 => true
 | j+1 => rowOK m p i j && (condense m i j % p == 0)
def allOK (m : ZArray) (p : Int) (n : Nat) : Nat → Bool
 | 0 => true
 | i+1 => allOK m p n i && rowOK m p i n
def run : Nat → ZArray → Int → Int
 | 0, m, _ => m 0 0
 | n+1, m, p =>
   if p == 0 || m 0 0 == 0 then 0
   else if allOK m p (n+1) (n+1) then
     run n (fun i j => condense m i j / p) (m 0 0)
   else 0
def perm : Nat → Nat
 | 0 => 7 | 1 => 8 | 2 => 9 | 3 => 6 | 4 => 1
 | 5 => 2 | 6 => 3 | 7 => 0 | 8 => 4 | _ => 5
def checkdet (w a b : Nat) :=
 run 9 (fun i j => Poly.val (Int.ofNat (1 <<< w)) (Int.ofNat (1 <<< (w*a)))
     (Int.ofNat (1 <<< (w*a*b))) (Poly.coef (perm i) (perm j))) 1
end PlanarStar
