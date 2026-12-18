import os
import json, math, pathlib, sys

root=pathlib.Path(os.environ['FINCH_SHARDS_ROOT'])
n,a,b,c,block=map(int,sys.argv[1:])
mod=f'N{n:02d}_{a}_{b}_{c}'
d=root/'src'/'FinchShards'/mod
d.mkdir(parents=True,exist_ok=False)
grid=json.load(open(root/f'grid-{n:02d}.json'))
weights=next(row[4] for row in map(json.loads,open(os.environ['FINCH_SHARDS_WEIGHTS'])) if row[:4]==[n,a,b,c])
assert len(grid)==len(weights)>0
def lst(xs): return '['+','.join(map(str,xs))+']'
def pts(xs): return lst(f'({x},{y})' for x,y in xs)
def write(name,src): (d/(name+'.lean')).write_text(src)
ns='FinchShards.'+mod
write('Data',f'''import PlaneDiameter.UpperDistanceCert
import PlaneDiameter.UpperRecurrence
namespace {ns}
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence
{chr(10).join(f'def piece{i:02d} : Array Coord := #{pts(grid[start:start+80])}' for i,start in enumerate(range(0,len(grid),80)))}
def points : List Coord := List.flatten {lst(f'piece{i:02d}.toList' for i in range((len(grid)+79)//80))}
def weights : Array Int := #{lst(weights)}
def signed : List SignedCoord := points.zip weights.toList
def grid : Array Coord := gridCoords {n} (gridWidth {n}) (sortedTriple {a} {b} {c})
end {ns}
''')
write('Grid',f'''import {ns}.Data
namespace {ns}
open PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence
set_option maxRecDepth 65536
theorem exact_grid : grid = points.toArray := by
  unfold grid
  rw [← fastGridRec_eq]
  decide +kernel
#print axioms exact_grid
end {ns}
''')
names=[]
for start in range(0,len(grid),block):
    name=f'Chunk{start//block:03}'
    names.append(name)
    part=grid[start:start+block]
    dist=[[math.isqrt((x-v)**2+(y-w)**2) for v,w in grid] for x,y in part]
    r=[sum(d*j for d,j in zip(dr,weights)) for dr in dist]
    write(name,f'''import {ns}.Data
namespace {ns}.{name}
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperFastCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def blockPoints : List Coord := {pts(part)}
def blockSums : List Int := {lst(r)}
{chr(10).join(f'private def row{i:02d} : Array Nat := #{lst(drow)}' for i,drow in enumerate(dist))}
private def distances : List (List Nat) := {lst(f'row{i:02d}.toList' for i in range(len(dist)))}
theorem checked : blockSums = blockPoints.map (fastRow {ns}.signed) :=
  certRows_sound {ns}.signed blockPoints (ds := distances) (by decide +kernel)
#print axioms checked
end {ns}.{name}
''')
imports='\n'.join(f'import {ns}.{x}' for x in names)
pl=' ++ '.join(f'{x}.blockPoints' for x in names)
sl=' ++ '.join(f'{x}.blockSums' for x in names)
terms=', '.join(f'{x}.checked' for x in names)
write('Assemble',f'''import {ns}.GridJoin
{imports}
namespace {ns}
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperFastCheck PlaneDiameter.UpperFastProof PlaneDiameter.UpperRowCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def allPoints : List Coord := {pl}
def allSums : List Int := {sl}
theorem points_coverage : allPoints = points := by decide +kernel
theorem sums_sound : allSums = allPoints.map (fastRow signed) := by
  simp only [allSums, allPoints, List.map_append, {terms}]
theorem accepted : upperCheckGivenRows {n} points.toArray.size weights allSums.toArray = true := by decide +kernel
theorem passed : upperCheck {n} grid weights = true := by
  rw [exact_grid_pieces, ← check_eq]
  unfold fastCheck fastRows
  have h := accepted
  rw [sums_sound,points_coverage] at h
  simpa only [List.toList_toArray, signed] using h
#print axioms passed
end {ns}
''')
print(mod,len(grid),len(names))
