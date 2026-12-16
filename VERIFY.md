# Verification guide

The [proof](AnalyticArguments/PROOF.md) gives the analytic implications used by the [certificate readers](Certificates/README.md). Section 21 links each part of the proof to the corresponding program. Run all commands below from the repository root.

## Environment

The recorded runs used little-endian Linux x86-64 on an AMD EPYC 9355P with GCC 15.3.0 and Python 3.12.16. Use a C++20 compiler supporting signed 128-bit integers and OpenMP, Bash, GNU core utilities and xz. Leave assertions enabled in Python and C++. Use a writable checkout and a temporary directory on a filesystem that permits running the compiled programs.

Python needs NumPy, python-flint and gmpy2. To install the [tested versions](requirements.txt) in a fresh environment, run

```bash
python3.12 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
```

The checkers call `python3` and use `g++` unless `CXX` specifies another suitable compiler. No external graph generator, conic solver or network access is required for verification.

## Full replay

```bash
time WORKERS=8 MARK_WORKERS=4 bash check.sh
```

This is the stored route, also available as `bash check.sh --direct`. It reads the three compressed streams under [Witnesses](Witnesses/README.md) as well as the certificates common to both routes. The labelled Legendre and face readers check all the supplied vectors with integer arithmetic. The remaining comparisons use exact rational bounds and rigorous enclosures.

### Compact replay

```bash
time WORKERS=12 MARK_WORKERS=4 bash check.sh --compact
```

The compact route works without the entire `Witnesses/` directory. It proposes integer coefficients for 13,664 individual comparisons and for the 13,227 and 6,205 successful face comparisons. The readers recheck these proposals and require exact coverage. Floating-point search is confined to the proposal step. Differences in the compiler, processor and numerical libraries can cause a proposal to fail. In that case run the stored route. The large three-point certificates in `Certificates/` are common to both routes.

### How to recognize success

Require exit status zero and the final lines

```text
PASS auxiliary coverage and interval audit
PASS Thomson 20 case coverage, local uniqueness and all alternative hulls
PASS all N=20 finite proof obligations. See AnalyticArguments/PROOF.md.
```

The launcher verifies the file manifests, then runs the [global reductions and reference comparison](Certificates/cap/front.sh) and the [five alternative hull comparisons](Certificates/cap/tail.sh) concurrently. Logical dependencies are stated in the manuscript. Each group must succeed. Output is buffered by group, so the terminal may be quiet for several minutes. An intermediate report of six unresolved graphs describes the output of the earlier sieve.

`WORKERS` controls individual parallel loops and pools, from 1 through 64. `MARK_WORKERS` controls the parallel reference comparisons, from 1 through 12. Defaults are 8 and 3. The settings do not cap total concurrency across groups.

## Smaller checks

| Command | Scope |
|---|---|
| `bash check.sh --local` | Critical point, energy enclosure, symmetry and local uniqueness |
| `bash check.sh --audit` | Case partition, tree coverage, symmetry transfers and final intervals |
| `sha256sum -c Certificates/SHA256SUMS` | Integrity of the certificate programs, data and audit |
| `sha256sum -c Witnesses/SHA256SUMS` | Integrity of the three additional streams |

The audit takes the individual energy implications as input. A complete proof also requires their arithmetic verification. The [recorded runs](Verification/README.md) include all these checks.

To repeat the supplementary expansion of the signed edge and support polynomials in Section 20, run

```bash
(
  cd Certificates
  python3 -B chamber/direct.py 34744 chamber/final.xz base
  python3 -B chamber/direct.py 47496 chamber/h10s.xz base
)
```

This calculation shares the rational three-point checker and assembles the new polynomials independently of the default expansion.

## Rebuilding the manuscript

The PDF is included in the repository. Typesetting is optional. The recorded build used Pandoc 3.9, the Python packages typst 0.15.2, pypdf 7.4.0 and ReportLab 5.1.3, and the Libertinus Serif and DejaVu Sans fonts. The figure uses only the Python standard library. To regenerate both files, make Pandoc available on the path or set `PANDOC` to the executable, then run

```bash
python3 -B AnalyticArguments/diagram.py
python3 -B AnalyticArguments/pdf.py
```
