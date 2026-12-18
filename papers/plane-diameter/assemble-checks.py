"""Generate the Lean proof aggregator; Lean checks coverage and every witness."""
import json
import re
import sys
from collections import defaultdict
from pathlib import Path

here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve()
dst = root / 'src' / 'FinchVerified'
(dst / 'Ordinary').mkdir(parents=True, exist_ok=True)
def write_file(dst_path, data):
    if not dst_path.exists() or dst_path.read_bytes() != data:
        dst_path.write_bytes(data)

cases = {}
for src in (here / 'upper-cases').glob('Case*.lean'):
    if not re.fullmatch(r'Case\d{2}(?:_\d{2}){3}', src.stem):
        continue
    key = tuple(map(int,src.stem.removeprefix('Case').split('_')))
    assert key not in cases, key
    write_file(dst / 'Ordinary' / src.name, src.read_bytes())
    ns = src.stem.replace('Case','UpperCase')
    cases[key] = (f'FinchVerified.Ordinary.{src.stem}', f'{ns}.w', f'{ns}.passed')
write_file(dst / 'Reference.lean', (here / 'UpperSample.lean').read_bytes())
cases[(25,13,0,0)] = ('FinchVerified.Reference', 'splitWeights', 'actual_upper')
for n,a,b,c,_ in map(json.loads,(here / 'dense-cases/weights.jsonl').read_text().splitlines()):
    key = (n,a,b,c)
    assert key not in cases, key
    ns = f'FinchShards.N{n:02d}_{a}_{b}_{c}'
    cases[key] = (f'{ns}.FinalCertificate', f'{ns}.weights', f'{ns}.passed')
assert len(cases)==292, len(cases)

def write(name, txt):
    write_file(dst / f'{name}.lean', txt.encode())
write('Interface', '''import PlaneDiameter.UpperGlobal
namespace FinchVerified
open PlaneDiameter PlaneDiameter.UpperCases PlaneDiameter.UpperGridData PlaneDiameter.UpperRowCheck
def Accepted (c : Case) : Prop :=
  ∃ z, upperCheck c.n (gridCoords c.n (gridWidth c.n) (sortedTriple c.a c.b c.c)) z = true
end FinchVerified
''')

groups = defaultdict(list)
for k, row in sorted(cases.items()):
    groups[k[0]].append((k,row))
for n,group in groups.items():
    imports = ''.join(f'import {row[0]}\n' for _,row in group)
    entries = ','.join('⟨' + ','.join(map(str,k)) + '⟩' for k,_ in group)
    have = ' | '.join('rfl' for _ in group)
    proof = '\n'.join('  · exact ⟨' + row[1] + ',' + row[2] + '⟩' for _,row in group)
    write(f'Band{n:02d}', 'import FinchVerified.Interface\n' + imports + f'''
namespace FinchVerified
open PlaneDiameter.UpperCases
def band{n:02d} : List Case := [{entries}]
theorem verified{n:02d} : ∀ c ∈ band{n:02d}, Accepted c := by
  intro c hc
  simp only [band{n:02d},List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with {have}
{proof}
end FinchVerified
''')

names = sorted(groups)
imports = ''.join(f'import FinchVerified.Band{i:02d}\n' for i in names)
append = ' ++ '.join(f'band{i:02d}' for i in names)
choices = ' | '.join(f'h{i:02d}' for i in names)
proof = '\n'.join(f'  · exact verified{i:02d} c h{i:02d}' for i in names)
write('AllCases', imports + f'''
namespace FinchVerified
open PlaneDiameter PlaneDiameter.UpperCases PlaneDiameter.UpperGlobal
set_option maxRecDepth 10000
set_option maxHeartbeats 0

def exactRows : List Case := {append}

theorem complete : exactRows = checkedCases := by decide +kernel

theorem each_accepted : ∀ c ∈ checkedCases, Accepted c := by
  intro c hc
  rw [← complete] at hc
  simp only [exactRows,List.mem_append,or_assoc] at hc
  rcases hc with {choices}
{proof}

theorem tables : Tables := tables_from_cases each_accepted

#print axioms complete
#print axioms tables
end FinchVerified
''')
write('Main', '''import FinchVerified.AllCases
import PlaneDiameter.CompactLaw
import PlaneDiameter.Hausdorff
import PlaneDiameter.UniqueLaw
import PlaneDiameter.Tables

noncomputable section
namespace FinchVerified
open PlaneDiameter Set

/-- The sharp maximum for the original integral over real Borel laws,
without a numerical or certificate hypothesis. -/
theorem maximum {X : Set ℂ} (hn : X.Nonempty)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) : price X ≤ price reuleaux :=
  PlaneDiameter.maximum (PlaneDiameter.Tables.tests tables) hn h

theorem circumradius_stability {X : Set ℂ}
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hd : ∃ x∈X, ∃ y∈X, dist x y = 1) :
    ∃ c r, MinDisk X c r ∧ (1/2 ≤ r ∧ r ≤ 1/Real.sqrt 3) ∧
      price X ≤ price reuleaux - defect r/6000 ∧
      price reuleaux - defect r/6000 ≤ price reuleaux - 3/1000*(1/Real.sqrt 3 - r) :=
  PlaneDiameter.main (PlaneDiameter.Tables.tests tables) h hd

theorem unique_constant_width {X : Set ℂ}
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hw : WidthOne X)
    (hc : IsCompact X) (hv : Convex ℝ X) (he : price X = price reuleaux) :
    ∃ c a, aligned c a '' X = reuleaux :=
  PlaneDiameter.unique (PlaneDiameter.Tables.tests tables) h hw hc hv he

theorem equal_price_iff_support {X : Set ℂ} (hc : IsCompact X) (hn : X.Nonempty)
    (hd : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    price X = price reuleaux ↔ ∃ c d, aligned c d '' X ⊆ reuleaux ∧
      ∃ μ : MeasureTheory.Measure ℂ, MeasureTheory.IsProbabilityMeasure μ ∧
        energy μ = price reuleaux ∧ μ.support ⊆ aligned c d '' X :=
  PlaneDiameter.CompactLaw.equal_price_iff_support (PlaneDiameter.Tables.tests tables) hc hn hd

theorem hausdorff_stability {X : Set ℂ}
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hw : WidthOne X)
    (hc : IsCompact X) (hv : Convex ℝ X) :
    ∃ c d, Metric.hausdorffDist (aligned c d '' X) reuleaux ≤
      6000*(price reuleaux-price X) :=
  PlaneDiameter.Hausdorff.width_one_hausdorff_stability
    (PlaneDiameter.Tables.tests tables) h hw hc hv

theorem equal_price_iff_reference_support {X : Set ℂ}
    (hc : IsCompact X) (hn : X.Nonempty) (hd : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) :
    price X = price reuleaux ↔∃ c d, aligned c d '' X ⊆ reuleaux ∧
      PlaneDiameter.UniqueLaw.referenceLaw.support ⊆ aligned c d '' X :=
  PlaneDiameter.UniqueLaw.equal_price_iff_reference_support
    (PlaneDiameter.Tables.tests tables) hc hn hd

#print axioms equal_price_iff_reference_support
#print axioms hausdorff_stability
#print axioms maximum
#print axioms equal_price_iff_support
#print axioms circumradius_stability
#print axioms unique_constant_width

end FinchVerified
''')
print(f'{len(cases)} rows, {len(names)} bands')
