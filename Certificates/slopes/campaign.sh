#!/usr/bin/env bash
set -euo pipefail
cxx=${CXX:-g++}
"$cxx" -DGRID=14 -Dfit=first_fit -Dprepare=first_prepare -O3 -march=native -ffast-math -std=c++20 -c ../faces/face.cpp -o coarse.o
"$cxx" -DGRID=25 -DRATE=4 -O3 -march=native -ffast-math -std=c++20 -c slope.cpp -o refine.o
"$cxx" -O3 -march=native -std=c++20 -fopenmp -DCASCADE batch.cpp coarse.o refine.o -o cascade
