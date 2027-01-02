"""Replay the component's exact TeX revision history. No files are written."""
from hashlib import sha256
from pathlib import Path
import re

here = Path(__file__).resolve().parent
expected = {
 "model": [
  "54d6d3e46405c38dd93063e6cf9ed53f67835b8eff10c0be619211ef1b59ce6a",
  "2eb63c1210da3c4cd806fa1a061173b22bcd10a83d9918bf11e5e5aec5553a82",
  "af3db9ac28a93a7e692ae59e0faacc69f62560c10d41c1000a9c36263e73066a"],
 "smalltruth": [
  "11f0deb025d4fd1f6ec7d607bc7c116d5c8c995c282b7d13e77f880da9ab151c",
  "c5fea344a6b7a5e8f3e3d0be72be4b9230b66caca508de03dc419b9a257fcfc9",
  "2d9ce9a55a48354539e3ce895d73b4a45467501c3faa99fe36a4945993d618ed"]
}

header = re.compile(rb"@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@\n")

def patched(data, patch):
    old = data.splitlines(keepends=True)
    lines = patch.splitlines(keepends=True)
    if not lines[0].startswith(b"--- ") or not lines[1].startswith(b"+++ "):
        raise ValueError("patch header")
    out = []
    start, i = 0, 2
    while i < len(lines):
        h = header.fullmatch(lines[i])
        if h is None:
            raise ValueError("hunk header")
        x, n, y, m = [int(a or 1) for a in h.groups()]
        x -= int(n > 0)
        y -= int(m > 0)
        if not start <= x <= len(old):
            raise ValueError("hunk order")
        out.extend(old[start:x])
        if len(out) != y:
            raise ValueError("hunk start")
        start = x
        i += 1
        while i < len(lines) and not lines[i].startswith(b"@@"):
            tag, line = lines[i][:1], lines[i][1:]
            if tag not in (b"+", b"-", b" "):
                raise ValueError("patch marker")
            if tag != b"+":
                if start >= len(old) or old[start] != line:
                    raise ValueError("context mismatch")
                start += 1
            if tag != b"-":
                out.append(line)
            i += 1
        if start != x + n or len(out) != y + m:
            raise ValueError("hunk counts")
    return b"".join(out + old[start:])

if __name__ == "__main__":
    for basename, digests in expected.items():
        data = (here / f"{basename}-v1.tex").read_bytes()
        for v, digest in enumerate(digests, 1):
            if v > 1:
                delta = (here / f"{basename}-v{v-1}-v{v}.patch").read_bytes()
                try:
                    patched(data.replace(b"\n", b"\r\n"), delta)
                except ValueError:
                    pass
                else:
                    raise ValueError("context corruption went undetected")
                data = patched(data, delta)
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"{basename} v{v} digest")
            print(f"{basename} v{v} {len(data)} bytes {digest}")
        component = here.parent / f"{basename}.tex"
        if component.exists() and component.read_bytes() != data:
            raise ValueError("replayed component differs from adjacent TeX")
