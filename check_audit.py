"""Check the recorded Lean audit and scan all shipped project Lean sources."""
import re
import sys
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not use -O or PYTHONOPTIMIZE.")
audit = Path(sys.argv[1]).read_text(encoding="utf-8")
wanted = {
    "theorem1", "rank_upper_bound", "strong_chowla_milnor", "hamahata_5_2",
    "strong_hamahata", "theorem5", "theorem5_necessary", "hamahata_2_3_counterexample",
    "tau_transcendental", "from_assembly_types",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'HurwitzRank\.([\w_]+)' depends on axioms:\s*\[([^\]]*)\]", audit)
assert len(entries) == len(wanted), entries
assert {n for n, _ in entries} == wanted, entries
for n, a in entries:
    ids = {s.strip() for s in a.split(",")}
    assert ids <= allowed, (n, ids)
    print(n + ": " + ", ".join(sorted(ids)))
assert not re.search(r"(?i)(?:error:|warning:|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat)", audit)
project = [Path(n) for n in ("lakefile.lean", "HurwitzRank.lean", "Audit.lean", "Expanded.lean")]
project.extend(sorted(Path("HurwitzRank").glob("*.lean")))
upstream = sorted(Path("oai").rglob("*.lean"))
# Deliberately conservative: even standalone tokens in comments count.
bad = re.compile(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|skipKernelTC)\b")
for group, files in (("project", project), ("openai/math subset", upstream)):
    assert files
    for p in files:
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            assert not bad.search(line), (str(p), i, line)
    print(f"{group}: {len(files)} files, no forbidden tokens")
print("PASS: all expected axiom reports, no nonstandard dependencies.")
