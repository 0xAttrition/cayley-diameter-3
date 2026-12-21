# Five Cayley graphs of diameter 3

0xAttrition, 2026

Networks in which every node has the same number of links, any two nodes are at most 3 steps apart, and the network looks the same from every node.

| degree | vertices | group | largest Cayley graph we found elsewhere |
|---|---|---|---|
| 12 | **684** | SmallGroup(684,31) | 620 (Comellas, arXiv:2606.10954) |
| 15 | **1176** | SmallGroup(1176,221) | 1032 (Marosi's graph of degree 14 plus an involution) |
| 16 | **1458** | SmallGroup(1458,1499) | 1155 (Combinatorics Wiki) |
| 17 | **1650** | SmallGroup(1650,20) | 1260 (Combinatorics Wiki) |
| 18 | **1911** | SmallGroup(1911,8) | 1746 (Rajiv, doi:10.5281/zenodo.21180071) |

This is about Cayley graphs only. Without that condition, larger graphs are known for all five degrees: 831, 1899, 2304, 2448 and 2592 vertices. We computed the symmetries of the larger graphs we could download, and none of them is a Cayley graph. We make no claim that our orders are optimal.

The last column was checked on 21 December 2026 against the Combinatorics Wiki, Comellas's table, GitHub, arXiv and Zenodo. M. Conder's "Largest Cayley graphs with prescribed degree and diameter" (submitted July 2026) was not available to us.

## Files

- `graphs/`: the generators as permutations, one per line. The vertices are the elements of the group they generate, and g is joined to gs for every generator s.
- `scripts/check.py`: rebuilds each graph and measures it. With `--edges` it also writes edge lists.
- `DDCore.lean`, `Cay_*.lean`, `Main.lean`: the Lean proof that each graph has the stated degree, order and diameter.

## Check

```bash
python scripts/check.py             # standard library only

lake exe cache get                  # Lean 4.36.0, uses Mathlib
lake build
```

The graphs were found by simulated annealing over generating sets that are invariant under an automorphism of the group.
