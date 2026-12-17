import PlaneDiameter.ConicData

/-! The 46,656 square-root distances are checked by ordinary kernel reduction.
The six-row blocks bound memory consumption during elaboration. -/
namespace PlaneDiameter.Conic
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
private def block (k : ℕ) := sumN (fun j => wt (6*k+j)*oneRow (6*k+j)) 6
private theorem b0 : block 0 = 20107795810347574101072747919414234536 := by decide +kernel
private theorem b1 : block 1 = 197180599756742740490732779118468435 := by decide +kernel
private theorem b2 : block 2 = 217441483540504693488628058965019553 := by decide +kernel
private theorem b3 : block 3 = 225038268576392162704546776209664552 := by decide +kernel
private theorem b4 : block 4 = 226200616450176284997139405032369523 := by decide +kernel
private theorem b5 : block 5 = 223114391051004076754458607244665837 := by decide +kernel
private theorem b6 : block 6 = 216714631080424305894330815108554754 := by decide +kernel
private theorem b7 : block 7 = 207323369881644009488066561600721358 := by decide +kernel
private theorem b8 : block 8 = 194738310675263053987504698259082497 := by decide +kernel
private theorem b9 : block 9 = 177914454738676157839493515571387331 := by decide +kernel
private theorem b10 : block 10 = 153489372037403487943961311768618549 := by decide +kernel
private theorem b11 : block 11 = 103969085010730086022531138789986659 := by decide +kernel
private theorem b12 : block 12 = 20107795810420868709427500043935256366 := by decide +kernel
private theorem b13 : block 13 = 197180599756304639778905392820770399 := by decide +kernel
private theorem b14 : block 14 = 217441483540138890298260914702161639 := by decide +kernel
private theorem b15 : block 15 = 225038268576135125574640541704818954 := by decide +kernel
private theorem b16 : block 16 = 226200616450038956778979787588910781 := by decide +kernel
private theorem b17 : block 17 = 223114391050986043538500597717945795 := by decide +kernel
private theorem b18 : block 18 = 216714631080518257900376906003108414 := by decide +kernel
private theorem b19 : block 19 = 207323369881837505832766632984276382 := by decide +kernel
private theorem b20 : block 20 = 194738310675538859051163532391671349 := by decide +kernel
private theorem b21 : block 21 = 177914454739010728683817033073286243 := by decide +kernel
private theorem b22 : block 22 = 153489372037760130621729685108084657 := by decide +kernel
private theorem b23 : block 23 = 103969085011013888187372195791748341 := by decide +kernel
private theorem b24 : block 24 = 20107795810420852542079245668611297344 := by decide +kernel
private theorem b25 : block 25 = 197180599756233006683879089754853321 := by decide +kernel
private theorem b26 : block 26 = 217441483540003930129980295754482607 := by decide +kernel
private theorem b27 : block 27 = 225038268575936680295296384809759388 := by decide +kernel
private theorem b28 : block 28 = 226200616449780198461938129186671573 := by decide +kernel
private theorem b29 : block 29 = 223114391050672574042219776581614959 := by decide +kernel
private theorem b30 : block 30 = 216714631080157819667510332782982838 := by decide +kernel
private theorem b31 : block 31 = 207323369881440059403925589210489774 := by decide +kernel
private theorem b32 : block 32 = 194738310675117227004359639808291339 := by decide +kernel
private theorem b33 : block 33 = 177914454738582634724785706546239997 := by decide +kernel
private theorem b34 : block 34 = 153489372037355124404335193652562399 := by decide +kernel
private theorem b35 : block 35 = 103969085010717173640843178218079961 := by decide +kernel

private theorem addN (f : ℕ → ℕ) (a n : ℕ) :
    sumN f (a+n) = sumN f a + sumN (fun j => f (a+j)) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    change sumN f (a+n) + f (a+n) = sumN f a + (sumN (fun j => f (a+j)) n + f (a+n))
    rw [ih, Nat.add_assoc]

private theorem chunkN (f : ℕ → ℕ) (n : ℕ) :
    sumN f (6*n) = sumN (fun k => sumN (fun j => f (6*k+j)) 6) n := by
  induction n with
  | zero => simp [sumN]
  | succ n ih => rw [Nat.mul_succ,addN,ih]; rfl
private def charges : Array ℕ := #[20107795810347574101072747919414234536,197180599756742740490732779118468435,217441483540504693488628058965019553,225038268576392162704546776209664552,226200616450176284997139405032369523,223114391051004076754458607244665837,216714631080424305894330815108554754,207323369881644009488066561600721358,194738310675263053987504698259082497,177914454738676157839493515571387331,153489372037403487943961311768618549,103969085010730086022531138789986659,20107795810420868709427500043935256366,197180599756304639778905392820770399,217441483540138890298260914702161639,225038268576135125574640541704818954,226200616450038956778979787588910781,223114391050986043538500597717945795,216714631080518257900376906003108414,207323369881837505832766632984276382,194738310675538859051163532391671349,177914454739010728683817033073286243,153489372037760130621729685108084657,103969085011013888187372195791748341,20107795810420852542079245668611297344,197180599756233006683879089754853321,217441483540003930129980295754482607,225038268575936680295296384809759388,226200616449780198461938129186671573,223114391050672574042219776581614959,216714631080157819667510332782982838,207323369881440059403925589210489774,194738310675117227004359639808291339,177914454738582634724785706546239997,153489372037355124404335193652562399,103969085010717173640843178218079961]
private theorem checked_rows : ∀ k : Fin 36, block k.val = charges[k.val]! := by
  intro k
  fin_cases k
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8
  · exact b9
  · exact b10
  · exact b11
  · exact b12
  · exact b13
  · exact b14
  · exact b15
  · exact b16
  · exact b17
  · exact b18
  · exact b19
  · exact b20
  · exact b21
  · exact b22
  · exact b23
  · exact b24
  · exact b25
  · exact b26
  · exact b27
  · exact b28
  · exact b29
  · exact b30
  · exact b31
  · exact b32
  · exact b33
  · exact b34
  · exact b35
theorem weight_sum : sumN wt 216 = 1000000000000 := by decide +kernel
theorem fee_exact : sumN (fun i => wt i*oneRow i) 216 =
    66752761179583535866896473835822138404 := by
  rw [show 216 = 6*36 by decide,chunkN]
  change sumN block 36 = _
  calc
    sumN block 36 = ∑ i : Fin 36, block i.val := sumN_eq _ _
    _ = ∑ i : Fin 36, charges[i.val]! :=
      Finset.sum_congr rfl (fun i _ => checked_rows i)
    _ = sumN (fun k => charges[k]!) 36 := (sumN_eq _ _).symm
    _ = _ := by decide +kernel

end PlaneDiameter.Conic
