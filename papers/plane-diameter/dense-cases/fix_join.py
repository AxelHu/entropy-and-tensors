import os
from pathlib import Path
import re,sys
root=Path(os.environ['FINCH_SHARDS_ROOT'])
n,a,b,c=map(int,sys.argv[1:])
mod=f'N{n:02d}_{a}_{b}_{c}'
ns='FinchShards.'+mod
d=root/'src'/'FinchShards'/mod
f=d/'GridJoin.lean'
s=f.read_text()
header=s[:s.index('theorem panel0')]
blocks=re.findall(r'(theorem panel\d.*?)(?=\ntheorem|\n#print)',s,flags=re.S)
assert len(blocks)==6,len(blocks)
tiles=[]
for i,proof in enumerate(blocks):
    local=[x for x in re.findall(r'Tile\d_\d+',proof) if x not in []]
    local=list(dict.fromkeys(local))
    if len(local)<2: proof=proof.replace('[List.map_append, ','[')
    if not local: proof=proof.replace('rw [h]\n  simp only [List.map_nil]','rw [h]; simp only [List.map_nil]')
    (d/f'JoinPanel{i}.lean').write_text('import '+ns+'.GridCore\n'+''.join('import '+ns+'.'+x+'\n' for x in local)
        +header[header.index('namespace '):]+proof+'\nend '+ns+'\n')
    tiles.append(' ++ '.join(x+'.expected' for x in local) if local else '[]')
preamble=''.join(f'import {ns}.JoinPanel{i}\n' for i in range(6))+header[header.index('namespace '):]
terms=' ++ '.join('('+x+')' for x in tiles)
(d/'GridLiteral.lean').write_text(preamble+f'''def byPanels : List Coord := {terms}
theorem literal_checked : byPanels = points := by decide +kernel
#print axioms literal_checked
end {ns}
''')
f.write_text(f'''import {ns}.GridLiteral
namespace {ns}
open PlaneDiameter.UpperDistanceCert PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem combine_panels : fastGridRec {n} (gridWidth {n}) (sortedTriple {a} {b} {c}) = byPanels.toArray := by
  change ((List.finRange 3).flatMap (fun j => (List.range (innerParts {n})).map (vertex j false) ++
    (List.range (outerParts {n} (gridWidth {n}) (sortedTriple {a} {b} {c} j))).map (vertex j true))).toArray = _
  rw [show List.finRange 3 = [0,1,2] from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil,panel0,panel1,panel2,panel3,panel4,panel5,
    byPanels,List.append_assoc,List.append_nil]
theorem exact_grid_pieces : grid = points.toArray :=
  (fastGridRec_eq _ _ _).symm.trans (combine_panels.trans (congrArg List.toArray literal_checked))
#print axioms exact_grid_pieces
end {ns}
''')
