"""Run with Python 3. Place both CSV files next to this script."""
import csv
from decimal import Decimal
from itertools import combinations
from math import prod
from pathlib import Path

UNIT = 10**6

def units(s):
    v = Decimal(s) * UNIT
    if v != int(v):
        raise ValueError(s)
    return int(v)

def check(name):
    with Path(__file__).with_name(name).open() as f:
        rows = list(csv.DictReader(f))
    boxes = {tuple(units(row[k]) for k in ('Lx','Ly','Lz')) for row in rows}
    if len(boxes) != 1:
        raise ValueError('Inconsistent dimensions')
    box = boxes.pop()
    if name == 'cube.csv' and len(set(box)) != 1:
        raise ValueError('Unequal sides')
    balls = [(int(row['r']), tuple(units(row[k]) for k in 'xyz')) for row in rows]
    if sorted(r for r, _ in balls) != list(range(1,101)):
        raise ValueError('Invalid radii')
    for r, p in balls:
        for x, length in zip(p, box):
            if min(x, length-x) < r*UNIT:
                raise ValueError(('Wall',r))
    for (r,p), (s,q) in combinations(balls,2):
        if sum((a-b)**2 for a,b in zip(p,q)) < ((r+s)*UNIT)**2:
            raise ValueError(('Overlap',r,s))
    print(name, 'OK, volume =', Decimal(prod(box))/UNIT**3)

if __name__ == '__main__':
    check('box.csv')
    check('cube.csv')
