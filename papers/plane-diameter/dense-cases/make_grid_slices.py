import os
import json, pathlib, sys
root=pathlib.Path(os.environ['FINCH_SHARDS_ROOT'])
n,a,b,c,block=map(int,sys.argv[1:])
mod=f'N{n:02d}_{a}_{b}_{c}'
d=root/'src'/'FinchShards'/mod
grid=json.load(open(root/f'grid-{n:02d}.json'))
parts=json.load(open(root/f'parts-{n:02d}.json'))
assert len(parts)==6 and sum(parts)==len(grid)
ns='FinchShards.'+mod
def write(name,s): (d/(name+'.lean')).write_text(s)
def lst(xs): return '['+','.join(map(str,xs))+']'
def pts(xs): return lst(f'({x},{y})' for x,y in xs)
write('GridCore',f'''import {ns}.Data
namespace {ns}
open PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperTaylor PlaneDiameter.UpperCoordinates
def vertex (j : Fin 3) (outer : Bool) (i : Nat) : Coord :=
  let m := gridWidth {n}
  let k := sortedTriple {a} {b} {c}
  let b := betaSeed {n}
  let r := snapped (1/(2*(phaseRatRec b).1))
  if outer then
    let p := phaseRatRec (outerAngleSeed {n} m k j i)
    (snap outputScale (r*p.1),snap outputScale (r*p.2))
  else
    let q := phaseRatRec (angleSeed {n} m k j)
    let p := phaseRatRec (innerAngleSeed {n} m k j i)
    (snap outputScale (p.1-r*q.1),snap outputScale (p.2-r*q.2))
end {ns}
''')
pieces=[]
proofs=[]
now=0
for p,length in enumerate(parts):
    j=p//2
    outer='true' if p%2 else 'false'
    count=f'outerParts {n} (gridWidth {n}) (sortedTriple {a} {b} {c} {j})' if p%2 else f'innerParts {n}'
    lname=f'panel{p}'
    panel=f'(List.range ({count})).map (vertex {j} {outer})'
    siblings=[]
    for start in range(0,length,block):
        name=f'Tile{p}_{start//block:03}'
        siblings.append(name)
        xs=grid[now+start:now+min(start+block,length)]
        write(name,f'''import {ns}.GridCore
namespace {ns}.{name}
open PlaneDiameter.UpperDistanceCert
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def indices : List Nat := List.range' {start} {len(xs)}
def expected : List Coord := (#{pts(xs)} : Array Coord).toList
theorem check : indices.map (vertex {j} {outer}) = expected := by decide +kernel
#print axioms check
end {ns}.{name}
''')
    now+=length
    concat=' ++ '.join(f'{nm}.indices' for nm in siblings) or '[]'
    expected=' ++ '.join(f'{nm}.expected' for nm in siblings) or '[]'
    proofs.append(f'''theorem {lname} : {panel} = {expected} := by
  have h : List.range ({count}) = {concat} := by decide +kernel
  rw [h]
  simp only [List.map_append, {', '.join(nm+'.check' for nm in siblings) if siblings else 'List.map_nil'}]
''')
    pieces.extend(siblings)
imports='\n'.join(f'import {ns}.{x}' for x in pieces)
write('GridJoin',f'''import {ns}.GridCore
{imports}
namespace {ns}
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence
set_option maxRecDepth 65536
set_option maxHeartbeats 0
{''.join(proofs)}
theorem exact_grid_pieces : grid = points.toArray := by
  unfold grid
  rw [← fastGridRec_eq]
  change ((List.finRange 3).flatMap (fun j => (List.range (innerParts {n})).map (vertex j false) ++
    (List.range (outerParts {n} (gridWidth {n}) (sortedTriple {a} {b} {c} j))).map (vertex j true))).toArray = _
  rw [show List.finRange 3 = [0,1,2] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,panel0,panel1,panel2,panel3,panel4,panel5]
  decide +kernel
#print axioms exact_grid_pieces
end {ns}
''')
(root/f'{mod}.tiles').write_text('\n'.join(pieces)+'\n')
print(mod,len(pieces))
