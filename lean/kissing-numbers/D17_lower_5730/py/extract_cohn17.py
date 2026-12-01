#!/usr/bin/env python3
"""Write py/config.json from H. Cohn's dimensions1-24.txt (DSpace at MIT, hdl 1721.1/153312).
Usage: python3 -I extract_cohn17.py <dimensions1-24.txt> <config.json>
Checks the file's SHA-256, takes the 'Dimension: 17' section (5730 points, inner-product coefficients
1 x16 and 2), and verifies every pair exactly: squared norm 72, distinct pairs with inner product <= 36."""
import hashlib, json, sys
SHA = "81733b15cbbb82eb73090afb80ce038a482e0e728c16d8472faa95ac4ffbee7c"
raw = open(sys.argv[1], "rb").read()
assert hashlib.sha256(raw).hexdigest() == SHA, "SHA-256 mismatch"
L = raw.decode().splitlines(); i = L.index("Dimension: 17")
assert L[i+1] == "Number of points: 5730" and L[i+2] == "Inner product coefficients: " + ",".join(["1"]*16 + ["2"]) and L[i+3] == "Points:"
V = [[int(x) for x in L[j].split(",")] for j in range(i+4, i+4+5730)]
W = [1]*16 + [2]
ip = lambda a, b: sum(w*x*y for w, x, y in zip(W, a, b))
assert len({tuple(v) for v in V}) == 5730 and all(ip(v, v) == 72 for v in V)
assert all(ip(V[a], V[b]) <= 36 for a in range(5730) for b in range(a+1, 5730))
json.dump({"V": V, "source": "dimensions1-24.txt (DSpace 1721.1/153312), Dimension 17 section, rows in file order", "sha256": SHA}, open(sys.argv[2], "w"))
