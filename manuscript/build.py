"""Build the papers, export the real paper as one TeX file, or verify Hexagon v1."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PAPERS = ("finite44", "quaternionic", "complex", "matrices")


def single_source(directory):
    """Expand the real paper's local, single-line input directives."""
    source = (directory / "finite44.tex").read_bytes()

    def insert(match):
        name = match[1].decode("ascii")
        return (directory / (name + ".tex")).read_bytes().rstrip() + b"\n"

    source = re.sub(rb"(?m)^\\input\{([a-z-]+)\}\r?\n", insert, source)
    if b"\\input{" in source or b"\\include{" in source:
        raise ValueError("unexpanded TeX input")
    return source


def check_archive():
    archive = HERE / "hexagon-v1"
    record = json.loads((HERE.parent / "notes/audit/finite44-hexagon.json").read_bytes())
    for name, field in (("published.tex", "texSHA256"), ("published.pdf", "publishedPdfSHA256")):
        if sha256((archive / name).read_bytes()).hexdigest() != record[field]:
            raise ValueError(f"published digest mismatch for {name}")
    if single_source(archive) != (archive / "published.tex").read_bytes():
        raise ValueError("the archived split source differs from the deposited source")
    print(f"Verified {record['versionId']} source and PDF hashes and split source.")


def build(paper):
    with tempfile.TemporaryDirectory() as tmp:
        cmd = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
               f"-output-directory={tmp}", paper + ".tex"]
        for _ in range(2):
            run = subprocess.run(cmd, cwd=HERE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if run.returncode:
                sys.stderr.buffer.write(run.stdout)
                run.check_returncode()
        log = (Path(tmp) / (paper + ".log")).read_text(errors="replace")
        if re.search(r"undefined (references|citations)|multiply defined|Rerun to get", log):
            raise ValueError(f"unresolved references in {paper}")
        for line in log.splitlines():
            if "Warning:" in line or "Overfull" in line:
                print(f"{paper}  {line}", file=sys.stderr)
        dest = HERE / (paper + ".pdf")
        shutil.copyfile(Path(tmp) / dest.name, dest)
        print(f"Built {dest.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--all", action="store_true", help="build all four current PDFs")
    mode.add_argument("--single", action="store_true", help="write the real paper to standard output as one TeX file")
    mode.add_argument("--check-archive", action="store_true", help="verify the original source and PDF")
    args = parser.parse_args()
    if args.single:
        sys.stdout.buffer.write(single_source(HERE))
    elif args.check_archive:
        check_archive()
    else:
        for name in PAPERS if args.all else PAPERS[:1]:
            build(name)
