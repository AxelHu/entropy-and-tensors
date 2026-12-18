import os, re, sys, json
from pathlib import Path
r=Path(os.environ['FINCH_SHARDS_ROOT'])
n,a,b,c,g=map(int,sys.argv[1:])
mod=f'N{n:02d}_{a}_{b}_{c}'
ns='FinchShards.'+mod
d=r/'src'/'FinchShards'/mod
chunks=sorted(p.stem for p in d.glob('Chunk*.lean'))
nums=[int(v) for x in chunks for v in re.search(r'def blockSums : List Int := \[([^\]]*)\]',(d/(x+'.lean')).read_text())[1].split(',')]
weights_path=os.environ['FINCH_SHARDS_WEIGHTS']
weights=next(row[4] for row in map(json.loads,open(weights_path)) if row[:4]==[n,a,b,c])
assert len(weights)==len(nums)
fee=sum(x*y for x,y in zip(nums,weights))
def out(name, imports, body):
 text=''.join(f'import {ns}.{x}\n' for x in imports)
 text+=f'''namespace {ns}
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperFastCheck PlaneDiameter.UpperFastProof PlaneDiameter.UpperRowCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0
'''
 (d/(name+'.lean')).write_text(text+body+f'\nend {ns}\n')
groups=[]
for start in range(0,len(chunks),g):
 i=start//g
 name=f'JoinRows{i:02}'
 groups.append(name)
 xs=chunks[start:start+g]
 pts=' ++ '.join(f'{x}.blockPoints' for x in xs)
 sums=' ++ '.join(f'{x}.blockSums' for x in xs)
 correct=', '.join(f'{x}.checked' for x in xs)
 simp_append='List.map_append, ' if len(xs)>1 else ''
 out(name,xs,f'''def {name}_points : List Coord := {pts}
def {name}_sums : List Int := {sums}
theorem {name}_checked : {name}_sums = {name}_points.map (fastRow signed) := by
  simp only [{name}_sums, {name}_points, {simp_append}{correct}]
''')
pts=' ++ '.join(f'{x}_points' for x in groups)
sums=' ++ '.join(f'{x}_sums' for x in groups)
correct=', '.join(f'{x}_checked' for x in groups)
map_append = 'List.map_append, ' if len(groups)>1 else ''
out('RowResults',groups,f'''def allPoints : List Coord := {pts}
def allSums : List Int := {sums}
theorem points_coverage : allPoints = points := by decide +kernel
theorem sums_sound : allSums = allPoints.map (fastRow signed) := by
  simp only [allSums, allPoints, {map_append}{correct}]
''')
out('RowFee',['RowResults'],f'''
def fixedFee : Int := {fee}
theorem fee_exact : signedFee allSums.toArray weights = fixedFee := by decide +kernel
''')
fee_file=d/'RowFee.lean'
src=fee_file.read_text()
lemma=Path(__file__).with_name('ZipFee.lean').read_text().split('\n',1)[1]
src=src.replace('namespace '+ns,lemma+'\nnamespace '+ns,1)
src=src.replace('theorem fee_exact : signedFee allSums.toArray weights = fixedFee := by decide +kernel',
    """theorem fee_exact : signedFee allSums.toArray weights = fixedFee := by
  rw [FinchShards.signedFee_zip _ _ (by decide +kernel)]
  decide +kernel""")
fee_file.write_text(src)
# Elaborate a handful of decision procedures per module. A single command
# with all scans inflated Lean's queued stack/address-space requirement.
scan_parts=[]
for start in range(0,len(groups),5):
 subset=groups[start:start+5]
 name=f'RowScan{start//5:02}'
 scan_parts.append(name)
 scans='\n'.join(f'theorem scan_{x} : {x}_sums.all (rowOK {n} fixedFee) = true := by decide +kernel' for x in subset)
 out(name,['RowFee'],scans)
checks=','.join('scan_'+x for x in groups)
split_all='List.all_append,' if len(groups)>1 else ''
join_all=',Bool.and_self' if len(groups)>1 else ''
out('RowFinal',scan_parts,f'''
theorem row_scan : allSums.toArray.all (rowOK {n} fixedFee) = true := by
  rw [← Array.all_toList,List.toList_toArray]
  simp only [allSums,{split_all}{checks}{join_all}]
theorem size_ok : (points.toArray.size == weights.size) = true := by
  rw [List.size_toArray]
  decide +kernel
theorem mass_ok : (weights.foldl (· + ·) 0 == mass) = true := by
  rw [← Array.foldl_toList]
  decide +kernel
theorem massAbs_ok : decide (weights.foldl (fun acc v => acc+(v.natAbs:ℤ)) 0 ≤ 2*mass) = true :=
  by rw [← Array.foldl_toList]; decide +kernel
theorem accepted : upperCheckGivenRows {n} points.toArray.size weights allSums.toArray = true := by
  simp only [upperCheckGivenRows,fee_exact,size_ok,mass_ok,massAbs_ok,row_scan,Bool.and_self]
''')
out('FinalCertificate',['GridJoin','RowFinal'],f'''
theorem passed : upperCheck {n} grid weights = true := by
  rw [exact_grid_pieces, ← check_eq]
  unfold fastCheck fastRows
  have h := accepted
  rw [sums_sound,points_coverage] at h
  simpa only [List.toList_toArray, signed] using h
#print axioms passed
''')
(r/f'{mod}.rowjoins').write_text('\n'.join(groups+['RowResults','RowFee']+scan_parts+['RowFinal','FinalCertificate'])+'\n')
