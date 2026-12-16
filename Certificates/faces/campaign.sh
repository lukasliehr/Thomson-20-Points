#!/usr/bin/env bash
set -euo pipefail
cxx=${CXX:-g++}
"$cxx" -DGRID=9 -Dfit=first_fit -Dprepare=first_prepare -O3 -march=native -ffast-math -std=c++20 -c face.cpp -o coarse.o
"$cxx" -DGRID=25 -O3 -march=native -ffast-math -std=c++20 -c columns.cpp -o refine.o
"$cxx" -O3 -march=native -std=c++20 -fopenmp -DCASCADE batch.cpp coarse.o refine.o -o cascade
