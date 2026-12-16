# Stored integer factors

The [default verification](../VERIFY.md#full-replay) reads all three files directly from this checkout. Together they occupy 54,759,132 compressed bytes. The [checksums](SHA256SUMS) use paths relative to the repository root.

| Stream | Input graphs | Accepted bounds | Payload per bound |
|---|---:|---:|---|
| [Individual](individual.bin.xz) | 13,664 | 13,664 | 500 signed 16-bit integers |
| [First face round](faces.bin.xz) | 19,825 | 13,227 | 736 signed 32-bit integers |
| [Signed edge round](slopes.bin.xz) | 6,598 | 6,205 | 952 signed 32-bit integers |

All integers are little-endian. The individual stream follows the order of the [checked partition](../Certificates/cap/split.py). Each record consists of six successive matrices with 20 columns and 9, 3, 4, 3, 2 and 4 rows, respectively. Their entries are in units of $2^{-15}$. The [reader](../Certificates/sieve/individual.cpp) derives the interval types from the corresponding adjacency masks.

The other two streams contain a one-byte flag per input graph, followed by the indicated vector only if the flag is one. A zero flag passes the key to the next stage. The [face reader](../Certificates/faces/reader.cpp) verifies the inequality on each accepted graph and reconstructs the list of remaining keys. Each list must agree byte for byte with the supplied complement.

The [compact replay](../VERIFY.md#compact-replay) regenerates all 33,096 integer vectors in temporary storage and uses the same arithmetic checks. It can run without this directory. The smaller trees and higher-order matrices shared by both routes are in [Certificates](../Certificates/).
