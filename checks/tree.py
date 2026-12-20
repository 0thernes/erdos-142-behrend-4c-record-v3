# SPDX-License-Identifier: Apache-2.0
"""Recompute the complete tracked-file list from exact Git blob bytes."""
import argparse
import hashlib
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parent.parent
LIST = "CHECKSUMS.sha256"


def git(*args, data=None):
    return subprocess.run(["git", *args], input=data, cwd=ROOT,
                          stdout=subprocess.PIPE, check=True).stdout


def files_at(tree):
    entries = {}
    for item in git("ls-tree", "-rz", tree).split(b"\0"):
        if not item:
            continue
        hdr, name = item.split(b"\t", 1)
        mode, kind, oid = hdr.split()
        if kind != b"blob" or mode not in (b"100644", b"100755"):
            raise ValueError(f"Unexpected object type for {name!r}")
        if any(c in name for c in (b"\n", b"\r", b"\\")):
            raise ValueError(f"Unsupported checksum path {name!r}")
        entries[name.decode()] = oid
    return entries


def render(entries):
    names = sorted(n for n in entries if n != LIST)
    if not names:
        raise ValueError("Empty Git tree")
    raw = git("cat-file", "--batch", data=b"".join(entries[n]+b"\n" for n in names))
    lines, pos = [], 0
    for name in names:
        end = raw.index(b"\n", pos)
        oid, kind, size = raw[pos:end].split()
        if kind != b"blob" or oid != entries[name]:
            raise ValueError(f"Object mismatch for {name}")
        pos = end+1
        end = pos+int(size)
        if raw[end:end+1] != b"\n":
            raise ValueError(f"Truncated object for {name}")
        digest = hashlib.sha256(raw[pos:end]).hexdigest()
        lines.append(f"{digest}  {name}\n")
        pos = end+1
    if pos != len(raw):
        raise ValueError("Extra Git output")
    return "".join(lines).encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="Read the Git index")
    parser.add_argument("--write", action="store_true", help="Refresh the list from staged files")
    args = parser.parse_args()
    if args.write and not args.staged:
        parser.error("--write requires --staged")
    tree = git("write-tree" if args.staged else "rev-parse",
               *([] if args.staged else ["HEAD^{tree}"])).decode().strip()
    entries = files_at(tree)
    expected = render(entries)
    if args.write:
        (ROOT/LIST).write_bytes(expected)
        print(f"Wrote {LIST}. Stage it and run this command with --staged alone.")
    elif LIST not in entries or git("cat-file", "blob", entries[LIST].decode()) != expected:
        raise SystemExit(f"{tree}: incomplete, changed or extra entries in {LIST}")
    else:
        print(f"Verified {expected.count(bytes([10]))} Git blobs in tree {tree}")


if __name__ == "__main__":
    main()
