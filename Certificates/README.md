# Certificates

The computational part of the proof consists of inequalities for the energy and of the enumeration
of triangulations. Each of these statements is established by exact data on which the Lean kernel
evaluates a checker. The checkers and the theorems that derive a mathematical statement from an
accepted check are in [LeanCode](../LeanCode). This folder holds the data, stored compressed: 51,718
generated Lean modules and 14,204 binary tables.

The modules are modules of the Lake library `T20`. Lean needs the module `T20.<Name>` as the file
`LeanCode/T20/<Name>.lean`, and it reads the tables while it compiles the modules, by paths relative
to the root of the repository. The program [unpack.py](unpack.py) writes all these files. The folders
only sort the archives. The archives of the tables are in the subfolders `Tables`.

| Folder | Data | Modules | Tables | MB |
| --- | --- | ---: | ---: | ---: |
| [Local](Local) | Two modules with generated proofs: a step of the contraction argument for triangulations (Section 8) and the positive definite forms of the local comparison (Section 3) | 2 | 0 | 0.04 |
| [Separation](Separation) | Polynomial inequalities for the separation of the points and for the numbers of near points (Section 5) | 85 | 0 | 0.3 |
| [Geometry](Geometry) | Polynomial inequalities for arcs that cross, for the covering of the sphere, for the contacts that are not edges, and for the degrees of the vertices (Sections 5 to 7) | 2,722 | 13 | 20 |
| [Gaps](Gaps) | The inequalities with a marked pair of points for the common neighbours of two points (Section 5) | 507 | 236 | 249 |
| [Census](Census) | The enumeration of the triangulations: the lists of the triangulations with 6 to 20 vertices, and for every splitting of a member either a reason why it need not be followed or a permutation that maps the result to a member of the next list (Section 8) | 7,989 | 6,563 | 303 |
| [Functions](Functions) | Tables of the functions of a triangle that the bounds share: its angles, the terms of two triangles with a common edge, and the errors of the interpolation (Sections 9 and 10) | 12,580 | 18 | 68 |
| [Pairs](Pairs) | The matrices for the 24,420 triangulations that are excluded by a bound with pairs of points (Section 9) | 565 | 7 | 28 |
| [Faces](Faces) | The matrices and the terms of the triangles for the 9,067 triangulations that are excluded by a bound with triangles (Section 9) | 19,023 | 6,734 | 584 |
| [Octa](Octa) | The inequality for triples that excludes the triangulation $T_5$ (Section 10) | 308 | 9 | 4 |
| [Chambers](Chambers) | The cuts and the inequalities for the triangulations $T_1$ and $T_2$ (Section 10) | 1,879 | 9 | 51 |
| [Trees](Trees) | The cuts and the trees of case distinctions for the triangulations $T_3$ and $T_4$ (Section 10) | 2,767 | 635 | 213 |
| [Reference](Reference) | The eleven lower bounds and the two inequalities with a quadratic term for the triangulation $T_0$ of the minimizer (Section 11) | 3,291 | 0 | 85 |

The sections are those of
[AnalyticArguments/analytic_arguments.pdf](../AnalyticArguments/analytic_arguments.pdf). The sizes
are those of the archives. The statements about the configuration of the theorem have most of their
data in the modules of [LeanCode/T20](../LeanCode/T20), and the statement on the polyhedron needs no
certificate.

## Modules and tables

A generated module contains integers, definitions that arrange them, and theorems that the Lean
kernel proves by evaluating a checker on the data: theorems of the form
`check data = true := by decide +kernel`. Some modules only join the statements of other modules of
their family. All of them were written by programs. Some headers name the program or its input; the
programs are not part of this repository, and nothing in the verification depends on them: Lean
checks the modules as they are.

Of the generated modules 14,127 take their numbers from a table, and so do 56 modules of
[LeanCode](../LeanCode). While Lean compiles such a module, an elaborator reads the file and turns its
content into natural numbers of the term.
From there on the numbers are part of the module like any others: the kernel evaluates the checker on
them, and the compiled module does not refer to the file. An error in a table can therefore make a
check fail, but it cannot lead to a wrong theorem.

## Unpacking

Lean needs the generated modules and the tables as files. In the root of the repository run

```sh
python3 Certificates/unpack.py
```

The program unpacks all archives and then compares every Lean module of the three libraries and every
table with the SHA-256 values of [MANIFEST.sha256](MANIFEST.sha256). It needs Python 3 and its
standard library only. The modules are written to `LeanCode/T20`, and the tables to the folders `cap`,
`checks`, `upstream` and `work` in the root of the repository, the paths that the modules name. Git
ignores all unpacked files. They have about 10 GB.

```sh
python3 Certificates/unpack.py --check    # only compare the files with the manifest
python3 Certificates/unpack.py --clean    # remove the unpacked files again
```
