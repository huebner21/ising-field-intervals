"""Check the executable Lean statistic on published rows. Use a local copy of the
Li–Li–Qi–Sun table pinned in README.md. No network access or changes to it.
Usage from Lean/ after lake build: python3 compare_rows.py /path/to/b_nk_n1_to_34.csv
"""
import csv
import hashlib
from math import comb
from pathlib import Path
import subprocess
import sys
import tempfile

def main():
    raw = Path(sys.argv[1]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != '0d96202bbdc5ed90d2a3b55c3bda7b519380f7eed95b51a73ca820c3696310e5':
        raise ValueError('Unexpected input digest')
    p = [[] for _ in range(35)]
    for i, j, z in list(csv.reader(raw.decode().splitlines()))[1:]:
        assert int(j) == len(p[int(i)])
        p[int(i)].append(int(z))
    rows = ['1,1']
    for i in range(1,35):
        assert len(p[i]) == 2*i+1
        # Expand 2 ((1-y)/4)^i P_i(y) into ascending powers of y.
        q = [0]*(3*i+1)
        for j, a in enumerate(p[i]):
            for k in range(i+1):
                q[j+k] += 2*a*(-1)**k*comb(i,k)
        rows.append(','.join(map(str,[4**i]+q)))
    code = """import Field.Algorithm
open FieldInterval
def parse (s : String) : List ℚ :=
  match (s.splitOn ",").map (fun x => x.toInt?.get!) with
  | [] => []
  | d :: xs => xs.map (fun x => (x:ℚ)/d)

def data : Array (List ℚ) := ((""" + '"' + '|'.join(rows) + '"' + """).splitOn "|").toArray.map parse
def tab : Table 35 := fun i => data[i.val]?.getD []
def main : IO Unit := do
  let f := evaluate tab
  let d := trials 35 f
  if d != (3739/8448,22433/50688) then throw (IO.userError "bisection")
  IO.println s!"Exact trial activities {d}"
  for (y,n) in ([(9/20,5366090831),(47/100,3994222457),(12/25,3395077012),(49/100,2889475141)] : List (ℚ × ℚ)) do
    let x := f y * 10^10
    if !(decide (n-1 < x ∧ x ≤ n)) then throw (IO.userError "moment check")
    IO.println s!"y = {y}, ceiling of 10^10 U = {n}"
  let I := cubic tab
  if !(decide (1/5 < I.1 ∧ I.1 < 203/1000 ∧ 252/1000 < I.2 ∧ I.2 < 253/1000)) then
    throw (IO.userError "starting interval")
  IO.println "Short-order branch passed for N = 34"
  if !(decide (shortOrder 1182)) || decide (shortOrder 1183) then throw (IO.userError "switch")
  let J := rationalInterval 2000 (fun y => 1-2*y)
  if !(decide (J.1 < J.2)) then throw (IO.userError "synthetic test")
  IO.println "Switch at L = 1183 and synthetic rational branch at L = 2000 passed"
"""
    with tempfile.TemporaryDirectory() as td:
        file = Path(td)/'CheckRows.lean'
        file.write_text(code)
        subprocess.run(['lake','env','lean','--run',str(file)], check=True)
if __name__ == '__main__':
    main()
