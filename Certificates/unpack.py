#!/usr/bin/env python3
"""Unpack the certificates and compare all Lean modules and tables with the manifest.

    python3 Certificates/unpack.py            unpack every archive below Certificates/, then check all files
    python3 Certificates/unpack.py --check    only compare the files with Certificates/MANIFEST.sha256
    python3 Certificates/unpack.py --clean    remove the unpacked files again

The archives `Certificates/<Topic>/*.tar.xz` contain the generated Lean modules of the library `T20`, and the
archives `Certificates/<Topic>/Tables/*.tar.xz` contain the binary tables that Lean reads while it compiles these
modules. The names in an archive are paths relative to the root of the repository. A table of more than 48 MiB is
stored in pieces `<path>@000`, `<path>@001`, ..., which this program joins.

`MANIFEST.sha256` lists the SHA-256 of every Lean module of the three libraries and of every table, with paths
relative to the root of the repository, in the format of `sha256sum`. The program needs Python 3 and its standard
library only. The option `--jobs N` sets the number of processes (default: all cores).
"""
import argparse
import hashlib
import os
import sys
import tarfile
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
MANIFEST = os.path.join(HERE, "MANIFEST.sha256")


def read_manifest():
    digests = {}
    with open(MANIFEST, encoding="utf-8") as lines:
        for line in lines:
            line = line.rstrip("\n")
            if line:
                digest, path = line.split("  ", 1)
                digests[path] = digest
    return digests


def local(path):
    return os.path.join(REPO, *path.split("/"))


def digest_of_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            block = f.read(1 << 20)
            if not block:
                return h.hexdigest()
            h.update(block)


def archives():
    return sorted(os.path.join(folder, name) for folder, _, files in os.walk(HERE)
                  for name in files if name.endswith(".tar.xz"))


def unpack_archive(job):
    """Write the files of one archive; return the problems and the pieces of large tables."""
    archive, digests, clean = job
    problems, pieces, count = [], [], 0
    with tarfile.open(archive, "r:xz") as tar:
        for entry in tar:
            path = entry.name.split("@")[0]
            if not entry.isfile() or path not in digests:
                problems.append((entry.name, "NOT IN THE MANIFEST"))
                continue
            count += 1
            target = local(entry.name)
            if clean:
                if os.path.exists(local(path)):
                    os.remove(local(path))
                continue
            data = tar.extractfile(entry).read()
            if path == entry.name:
                if hashlib.sha256(data).hexdigest() != digests[path]:
                    problems.append((path, "MISMATCH"))
                    continue
                target += ".part"
            os.makedirs(os.path.dirname(target), exist_ok=True)
            with open(target, "wb") as f:
                f.write(data)
            if path == entry.name:
                os.replace(target, local(path))
            else:
                pieces.append(entry.name)
    return problems, pieces, count


def join(job):
    path, pieces = job
    target = local(path)
    with open(target + ".part", "wb") as out:
        for piece in sorted(pieces):
            with open(local(piece), "rb") as f:
                while True:
                    block = f.read(1 << 20)
                    if not block:
                        break
                    out.write(block)
    os.replace(target + ".part", target)
    for piece in pieces:
        os.remove(local(piece))


def check_one(job):
    path, digest = job
    if not os.path.exists(local(path)):
        return path, "MISSING"
    return path, "ok" if digest_of_file(local(path)) == digest else "MISMATCH"


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--check", action="store_true", help="only compare the files with the manifest")
    parser.add_argument("--clean", action="store_true", help="remove the unpacked files")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1, help="number of processes")
    args = parser.parse_args()

    manifest = read_manifest()
    workers = max(1, args.jobs)
    if os.name == "nt":
        workers = min(workers, 61)  # the limit of ProcessPoolExecutor on Windows
    bad = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        if not args.check:
            jobs = [(archive, manifest, args.clean) for archive in archives()]
            large, files = {}, 0
            for done, (problems, pieces, count) in enumerate(pool.map(unpack_archive, jobs), 1):
                bad += problems
                files += count
                for piece in pieces:
                    large.setdefault(piece.split("@")[0], []).append(piece)
                if done % 25 == 0 or done == len(jobs):
                    print(f"  {done} of {len(jobs)} archives", flush=True)
            if args.clean:
                print("removed the unpacked files")
                return 0
            list(pool.map(join, sorted(large.items())))
        agree = 0
        for path, state in pool.map(check_one, sorted(manifest.items()), chunksize=64):
            if state == "ok":
                agree += 1
            else:
                bad.append((path, state))
    print(f"files of the manifest: {len(manifest)}; with the digest of the manifest: {agree}")
    for path, state in bad[:20]:
        print(f"  {state}: {path}", file=sys.stderr)
    if bad:
        print(f"FAILED: {len(bad)} files are missing or differ from the manifest", file=sys.stderr)
        return 1
    print("all files agree with the manifest")
    return 0


if __name__ == "__main__":
    sys.exit(main())
