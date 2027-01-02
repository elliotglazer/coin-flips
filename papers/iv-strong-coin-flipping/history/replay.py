"""Check the ten earlier source sets in memory and print their source map.

Run with Python 3.10+ from anywhere in this paper's tree. No files are written.
This checks documentary identity. No mathematical theorem depends on this code.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
paper = here.parent


def digest(blob):
    return sha256(blob).hexdigest()


def entries(path):
    result = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line or line.startswith("#"):
            continue
        match = re.fullmatch(r"([0-9a-f]{64})  ([a-z0-9-]+\.(?:tex|pdf))", line)
        if not match or match[2] in result:
            raise ValueError(f"unexpected or duplicate entry in {path.name}")
        result[match[2]] = match[1]
    if "main.tex" not in result:
        raise ValueError(f"no root in {path.name}")
    return result


def resolve(index, hashes):
    paths = {}
    for name, check in hashes.items():
        candidates = index.get(check)
        if not candidates:
            raise ValueError(f"missing {name} {check}")
        paths[name] = candidates[0]
    return paths


def included(paths):
    seen = set()
    todo = ["main.tex"]
    while todo:
        file = todo.pop()
        if file in seen:
            continue
        seen.add(file)
        for sub in re.findall(r"\\input\{([a-z0-9-]+)\}", paths[file].read_text(encoding="utf-8")):
            todo.append(sub + ".tex")
    return seen


def run():
    current = entries(paper / "PROOF-SOURCES.sha256")
    for file, check in current.items():
        if digest((paper / file).read_bytes()) != check:
            raise ValueError(f"changed release file {file}")
    print(f"release {len(current)} files pass")
    index = defaultdict(list)
    files = sorted(paper.glob("*.tex")) + sorted(here.rglob("*.tex"))
    files += sorted((paper / "research").rglob("*.tex"))
    for file in files:
        index[digest(file.read_bytes())].append(file)
    for number in range(10):
        hashes = entries(here / f"assembly-{number}.sha256")
        paths = resolve(index, hashes)
        if included(paths) != set(paths):
            raise ValueError(f"unreached inputs in assembly {number}")
        print(f"assembly {number} includes {len(paths)} TeX files")
        for name, source in paths.items():
            print(f"  {name} <- {source.relative_to(paper).as_posix()}")
        altered = hashes | {"main.tex": "0" * 64}
        try:
            resolve(index, altered)
        except ValueError:
            pass
        else:
            raise ValueError("missing input accepted")
    print("all source sets recovered, altered inputs rejected")


if __name__ == "__main__":
    run()
