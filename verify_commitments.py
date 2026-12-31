"""Verify that the released archives open the salted SHA-256 commitments published in v1.0.0 (doi:10.5281/zenodo.25831666)
and that the unpacked n_le_6/ and n_7_to_9/ trees match those archives byte-for-byte."""
import hashlib, json, pathlib, sys, zipfile

ROOT = pathlib.Path(__file__).resolve().parent
dual = json.loads((ROOT / "COMMITMENT_DUAL.json").read_text(encoding="utf-8"))
opening = json.loads((ROOT / "COMMITMENT_OPENING.json").read_text(encoding="utf-8"))

ok = True
for key, unpacked_dir in [("n_le_6", ROOT / "n_le_6"), ("n_7_to_9", ROOT / "n_7_to_9")]:
    item = opening["openings"][key]
    want_c = dual["commitments"][key]["commitment"]
    zpath = ROOT / item["archive"]
    zbytes = zpath.read_bytes()
    got_raw = hashlib.sha256(zbytes).hexdigest()
    got_c = hashlib.sha256(bytes.fromhex(item["salt_hex"]) + zbytes).hexdigest()
    c_ok = (got_c == want_c == item["commitment"]) and (got_raw == item["archive_sha256"])
    # Check unpacked tree byte-equality against zip contents
    tree_diffs = 0
    with zipfile.ZipFile(zpath) as zf:
        for info in zf.infolist():
            if info.is_dir():
                continue
            parts = info.filename.split("/", 1)
            rel = parts[1] if len(parts) == 2 else parts[0]
            fp = unpacked_dir / rel
            if not fp.exists() or fp.read_bytes() != zf.read(info.filename):
                tree_diffs += 1
    print(f"{key}: commitment_ok={c_ok} tree_diffs={tree_diffs} commitment={got_c}")
    if not c_ok or tree_diffs != 0:
        ok = False

sys.exit(0 if ok else 1)
