"""Run all four numerical programs and compare to the released records."""
from pathlib import Path
import math
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
number = re.compile(r'[-+]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][-+]?\d+)?')

def run(name):
    result = subprocess.run([sys.executable, '-B', str(root/'tools'/(name+'.py'))],
                            check=True, stdout=subprocess.PIPE, text=True).stdout
    reference = (root/'evidence'/(name+'.txt')).read_text(encoding='utf8')
    if name == 'sieve_bounds':
        if result != reference:
            raise ValueError('integer enclosures changed')
    else:
        if number.sub('#', result) != number.sub('#', reference):
            raise ValueError(f'{name} output format changed')
        for a, b in zip(number.findall(result), number.findall(reference), strict=True):
            if a != b and ('.' not in b or not math.isclose(float(a), float(b), rel_tol=1e-10, abs_tol=1e-10)):
                raise ValueError(f'{name}: got {a}, expected {b}')
    print('PASS', name)
    return result.splitlines()

def rows(lines, printed, digits):
    for row, ref in zip(lines, printed, strict=True):
        for v, target, prec in zip(row.split()[1:1+len(digits)], ref, digits, strict=True):
            # Each input is already rounded to 7 or 8 decimals by the script.
            if abs(float(v)-target) > 0.5 * (10**(-prec)+10**(-len(v.split('.')[1]))) + 1e-14:
                raise ValueError(f'Printed value {target} is inconsistent with {v}')

rows(run('dimer')[:8], [
    [3.99938,.003672,.017836,.004340,.498164],
    [2.24617,.029619,.091455,.035188,.485190],
    [1.22600,.098612,.204729,.112050,.450694],
    [-.01171,.386294,.360891,.266732,.306853],
    [-.59295,.609438,.340988,.198667,.195281],
    [-1.25922,.791759,.261439,.097674,.104120],
    [-2.89115,.945910,.117532,.020230,.027045],
    [-8.55275,.998646,.006946,.000406,.000677],
], [5,6,6,6,6])
rows(run('linear_sieve')[1:7], [
    [5.020947,4.617253,.403694,.200190,-.410323],
    [5.047084,3.696012,1.351072,1.147567,.537055],
    [5.050160,3.484670,1.565490,1.361986,.751473],
    [5.051563,3.347623,1.703940,1.500436,.889924],
    [5.052605,3.194080,1.858525,1.655021,1.044508],
    [5.053135,3.039471,2.013664,1.810160,1.199648],
], [6]*5)
run('phase')
run('sieve_bounds')
print('PASS 8 dimer rows, 6 linear-sieve rows, 4 toy examples, 5 signs')
