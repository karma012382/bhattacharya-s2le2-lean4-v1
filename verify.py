#!/usr/bin/env python3
"""Standalone zero-float verification suite for BalancedGrid (Python 3.10+ stdlib only).

Usage:
  python3 -I -B -X utf8 verify.py              # Full cleanroom verification (EXIT=0)
  python3 -I -B -X utf8 verify.py --force-fail # Negative-control mutant suite (EXIT=1)

Verification stages:
  1. SHA-256 manifest verification (MASTER_CHECKSUMS.sha256; ignores .git/, .lake/, and
     lake-manifest.json for git clone and local lake build compatibility) and AST scan confirming
     zero floating-point arithmetic (FloatOps=0).
  2. Static hygiene scan and clean serial Lean 4 compilation (-j1 -DautoImplicit=false -DwarningAsError=true)
     of all 20 BalancedGrid modules into an isolated temporary directory.
  3. Independent statement lock (all 20 public theorems) and zero-axiom verification (#print axioms
     for every public theorem plus an environment sweep across every declaration in all 20
     BalancedGrid modules, using none of propext, Classical.choice, or Quot.sound).
  4. Independent kernel re-verification with leanchecker (when leanchecker is available on PATH).
  5. Pure-integer numerical cross-checks (exhaustive small-grid enumeration, column-transfer DP,
     first-row (2m x 2n) / first-column (2n x 2m) constant-term formula B(m, n) = C(2n, n) * CT(A_m^n),
     exact B(6, n) for n = 0..9 and all 40 OEIS A172558 valuations, direct mod-512 verification of
     B(18, 7), B(10, 7), B(12, 7), Frobenius folding, and CT congruence).
"""
from __future__ import annotations

import ast
import hashlib
import itertools
import math
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.abspath(__file__))

LEAN_MODULES = [
    "BalancedGrid/Arith",
    "BalancedGrid/List",
    "BalancedGrid/Choose",
    "BalancedGrid/Sum",
    "BalancedGrid/Words",
    "BalancedGrid/Orbit",
    "BalancedGrid/Val",
    "BalancedGrid/Vec",
    "BalancedGrid/Defs",
    "BalancedGrid/Norm",
    "BalancedGrid/Pow2",
    "BalancedGrid/Sparse",
    "BalancedGrid/Poly",
    "BalancedGrid/Frob",
    "BalancedGrid/Core",
    "BalancedGrid/Bridge",
    "BalancedGrid/Symm",
    "BalancedGrid/Main",
    "BalancedGrid/PublicTheorem",
    "BalancedGrid",
]

PUBLIC_THEOREMS = [
    "BalancedGrid.bhattacharya_two_pow",
    "BalancedGrid.bhattacharya_two_pow_dvd",
    "BalancedGrid.bhattacharya_s2_eq_two",
    "BalancedGrid.bhattacharya_s2_le_two",
    "BalancedGrid.bhattacharya_s2_le_two_dvd",
    "BalancedGrid.bhattacharya_two_pow_independent",
    "BalancedGrid.bhattacharya_s2_le_two_independent",
    "BalancedGrid.exists_balanced_grid_enumeration",
    "BalancedGrid.balanced_grid_count_eq_B",
    "BalancedGrid.B_symm",
    "BalancedGrid.B_eq_unfolded",
    "BalancedGrid.V2_iff_dvd",
    "BalancedGrid.s2_unique",
    "BalancedGrid.bhattacharya_col6",
    "BalancedGrid.bhattacharya_6_7",
    "BalancedGrid.bhattacharya_pow2",
    "BalancedGrid.lemma_gap",
    "BalancedGrid.bhattacharya_sparse",
    "BalancedGrid.bhattacharya_three_pow",
    "BalancedGrid.scope_boundary_6_7_vs_7_7",
]

PROBE_LEAN_SOURCE = """import Lean.Util.CollectAxioms
import Lean.Elab.Command
import BalancedGrid

open BalancedGrid

example (m n : Nat) : B m n =
    ((words (words [false, true] (2 * n)) (2 * m)).filter (fun A =>
      allB (fun c => decide (cntT c = n)) A &&
      allB (fun i => decide (cntT (A.map (fun c => nthB c i)) = m)) (rangeL (2 * n)))).length :=
  rfl

example : ∀ a b n : Nat, b < a → ∃ q, B (2 ^ a + 2 ^ b) n = 2 ^ (2 * s2 n) * (2 * q + 1) :=
  bhattacharya_two_pow

example : ∀ a b n : Nat, b < a →
    2 ^ (2 * s2 n) ∣ B (2 ^ a + 2 ^ b) n ∧ ¬ 2 ^ (2 * s2 n + 1) ∣ B (2 ^ a + 2 ^ b) n :=
  bhattacharya_two_pow_dvd

example : ∀ m n : Nat, s2 m = 2 → ∃ q, B m n = 2 ^ (2 * s2 n) * (2 * q + 1) :=
  bhattacharya_s2_eq_two

example : ∀ m n : Nat, s2 m ≤ 2 ∨ s2 n ≤ 2 → ∃ q, B m n = 2 ^ (s2 m * s2 n) * (2 * q + 1) :=
  bhattacharya_s2_le_two

example : ∀ m n : Nat, s2 m ≤ 2 ∨ s2 n ≤ 2 →
    2 ^ (s2 m * s2 n) ∣ B m n ∧ ¬ 2 ^ (s2 m * s2 n + 1) ∣ B m n :=
  bhattacharya_s2_le_two_dvd

example : ∀ (s : Nat → Nat), s 0 = 0 → (∀ k, s (2 * k) = s k) → (∀ k, s (2 * k + 1) = s k + 1) →
    ∀ (a b n : Nat), b < a → ∀ (L : List (Nat → Nat → Bool)),
    EnumeratesBalancedGrids (2 ^ a + 2 ^ b) n L →
    2 ^ (2 * s n) ∣ L.length ∧ ¬ 2 ^ (2 * s n + 1) ∣ L.length :=
  bhattacharya_two_pow_independent

example : ∀ (s : Nat → Nat), s 0 = 0 → (∀ k, s (2 * k) = s k) → (∀ k, s (2 * k + 1) = s k + 1) →
    ∀ (m n : Nat) (L : List (Nat → Nat → Bool)), EnumeratesBalancedGrids m n L →
    (s m ≤ 2 ∨ s n ≤ 2) →
    2 ^ (s m * s n) ∣ L.length ∧ ¬ 2 ^ (s m * s n + 1) ∣ L.length :=
  bhattacharya_s2_le_two_independent

example : ∀ m n : Nat, ∃ L : List (Nat → Nat → Bool), EnumeratesBalancedGrids m n L :=
  exists_balanced_grid_enumeration

example : ∀ {m n : Nat} {L : List (Nat → Nat → Bool)},
    EnumeratesBalancedGrids m n L → L.length = B m n :=
  @balanced_grid_count_eq_B

example : ∀ m n : Nat, B m n = B n m := B_symm

example : ∀ m n : Nat, B m n =
    ((words (words [false, true] (2 * n)) (2 * m)).filter (fun A =>
      allB (fun c => decide (cntT c = n)) A &&
      allB (fun i => decide (cntT (A.map (fun c => nthB c i)) = m)) (rangeL (2 * n)))).length :=
  B_eq_unfolded

example : ∀ x e : Nat, V2 x e ↔ (2 ^ e ∣ x ∧ ¬ 2 ^ (e + 1) ∣ x) := V2_iff_dvd

example : ∀ (s : Nat → Nat), s 0 = 0 → (∀ k, s (2 * k) = s k) → (∀ k, s (2 * k + 1) = s k + 1) →
    ∀ n : Nat, s n = s2 n :=
  s2_unique

example : ∀ n : Nat, V2 (B 6 n) (2 * s2 n) := bhattacharya_col6
example : V2 (B 6 7) 6 := bhattacharya_6_7
example : ∀ k n : Nat, V2 (B (2 ^ k) n) (s2 n) := bhattacharya_pow2

example : ∀ c d M0 n : Nat, M0 + 1 < 2 ^ (c + 1) →
    ∃ C, B (2 ^ (c + 1 + d) + (M0 + 1)) n =
      B (2 ^ d) n * B (M0 + 1) n + 2 ^ (d + 2) * BalancedGrid.Base.choose (2 * n) n * C :=
  lemma_gap

example : ∀ n : Nat, ∀ es : List Nat, Sparse (s2 n) es → V2 (B (msum es) n) (s2 (msum es) * s2 n) :=
  bhattacharya_sparse

example : ∀ a b c n : Nat, c < b → b < a → s2 n + c ≤ b → 2 * s2 n + b ≤ a →
    V2 (B (2 ^ a + 2 ^ b + 2 ^ c) n) (3 * s2 n) ∧ s2 (2 ^ a + 2 ^ b + 2 ^ c) = 3 :=
  bhattacharya_three_pow

example : (s2 6 ≤ 2 ∨ s2 7 ≤ 2) ∧ ¬ (s2 7 ≤ 2 ∨ s2 7 ≤ 2) := scope_boundary_6_7_vs_7_7
""" + "".join(f"#print axioms {th}\n" for th in PUBLIC_THEOREMS) + """
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let kenv := env.checked.get
  let mut modCount : Nat := 0
  let mut declCount : Nat := 0
  let mut visited : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if modName == `BalancedGrid || modName.getRoot == `BalancedGrid then
      modCount := modCount + 1
      let mdata := env.header.moduleData[i]!
      for c in mdata.constNames do
        declCount := declCount + 1
        let axs ← collectAxioms c
        if !axs.isEmpty then
          throwError "declaration {c} in {modName} depends on axioms: {axs.toList}"
        let mut stack : List Name := [c]
        while !stack.isEmpty do
          match stack with
          | [] => pure ()
          | cur :: rest =>
            stack := rest
            if !visited.contains cur then
              visited := visited.insert cur
              match kenv.find? cur with
              | none =>
                if cur == c then
                  throwError "missing kernel constant in {modName}: {c}"
              | some info =>
                match info with
                | .axiomInfo _ =>
                  throwError "declaration {c} in {modName} reaches axiom: {cur}"
                | .opaqueInfo v =>
                  if cur == c then
                    throwError "opaque declaration in {modName}: {c}"
                  stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
                | .defnInfo v =>
                  stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
                | .thmInfo v =>
                  stack := v.type.getUsedConstants.toList ++ v.value.getUsedConstants.toList ++ stack
                | .ctorInfo v =>
                  stack := v.type.getUsedConstants.toList ++ stack
                | .recInfo v =>
                  stack := v.type.getUsedConstants.toList ++ stack
                | .inductInfo v =>
                  stack := v.type.getUsedConstants.toList ++ v.ctors ++ stack
                | .quotInfo _ =>
                  throwError "declaration {c} in {modName} reaches quotient primitive: {cur}"
  if modCount != 20 then
    throwError "expected 20 BalancedGrid modules, found {modCount}"
  if declCount == 0 then
    throwError "no declarations inspected"
  IO.println s!"ALL_DECLS_AXIOM_FREE={declCount} MODULES={modCount}"
"""

LAST_AXIOM_FREE_DECLS = 0

# OEIS A172558: B(6, n) for n = 0 .. 39 (number of 12 x 2n balanced binary matrices).
OEIS_A172558 = [
    1,
    924,
    32496156,
    3718394156400,
    729833528645228700,
    195428754450309450171024,
    64051375889927380035549804336,
    24197157773366540262083203214418624,
    10156485647319165206190655366818708639900,
    4623755659802671553551698062433487687144266000,
    2245303346871705713053772485416749032101579706759056,
    1149117665448855000264978621907995891698012821459796073024,
    614296398198959970292916110065589009675006577240398811720195376,
    340678798617027937548006289498472345938233341617022124743805425160000,
    194959389045624521320481519952078993357198450998259055554374179644802584000,
    114637281852114235710836098183358237071624086389573152361472397969213424874950400,
    69022944020030023312542888310310233217757065644071832782342000226113300787149823187100,
    42434429203230281067131168488931856499432500410749628345072864057318497428888893206734320400,
    26575392411214731448709270280270959369551674435160679551223198317063534709194378367679847422090000,
    16920764867547595846322045170420006321559169834498067660128352245842491240786548301416776157846151080000,
    10934832018880460077054599256171046680276435207633150209468176177878251901513689871161623568952235714659021200,
    7161995821779568341419177612285193429128653373221632115402361175948381723425233418177223316621500640236699696100800,
    4748425746315909834432456893941950029789886847441370802689793047266090369743377004939944572377662743609547563718505403200,
    3183416186054290042425059662819821305947069047435608750753884909959908904827789711165994775427477989516261164004777958626080000,
    2156049460899983042439832712395200071698230313593813293823557909631023619711017578960131651151377405671937069210273398747071011870000,
    1473968491869023972334714160178817330141724195833800080553081723938902851068981707835648482758280981029424849382507043495523528320440521024,
    1016403502067388862200690858972440764218771346082739041556312181781503101845322627774242120324219808975718678763452311052240442042327557651718976,
    706500188775062770617208340901943935041547688134163219012330335818606795602107379225209644068038206904022594400003022791564311748570298974593044774144,
    494739515985032316140250290411318734152361474800342811551450483898052790019570087408755746967724323039898702346615377827244026476209493914242837212279985600,
    348847172171349451987270101084553880538570253718469535730790893361854051696584400220774624276201610094717960419608796999522530782143735556434241187069174475372800,
    247563597833475185996939707634963333694231278102380840461125650109958104386808715396771013811830264394589040244816882635721870761458459605685249588422394356741408852736,
    176746027726596421414649814571136988700412478493654239554775501768648762501026095966384900547505772411441024514569663424518515789135580098886479730113730653320496206463765504,
    126899330245466485869446233481989099805361842752082949060041847189248771189770080709851015821399754862546811475368703224605524408903571710139199380060102196118878157274968130222236,
    91593858459306323027706951488366261241492305385337338130987368053597278149349920132350401615886628214611206766322596796019265125471566152405350495525718748783101777754032251468100387600,
    66440758961375770343934394826872210941668615380943204969830736080063393031473399807158968698709464538443012031499583402165298031130008196291690805696967002717597478834408812445687960938826000,
    48421654653078504183719986441098476027426888855685154542376180749321326932241811961590066514534263074683201007329264735419328780573382601061416593208713551619801420776203936904198724965152167260224,
    35446023603003650816077203251066915420205441300008103794039973814581703879303618210867733376328809563021483300985603614403442391536746613857516343615702551109616500791467844282250247480894934712908826896,
    26056352551248848541644288596600378537526510334096037528412877752582980990295063192119803883075739552545518364814803455791379134292472980289121952593026855028671099708020002851306793949113782926313089663059904,
    19230102072951999248157922409600971999204287870473696775369696712867076015186653611936006434153384926770119532779543556846791267978970404970822491099946960431856308409731331317938840775270779322693994310761381960000,
    14245659169890609840366445449462855141664631721109927778087155837572619108290035254319526814022951399603010037140552834088589211216198793779787759690252084461905691037056207133133106930209326454803087010845579554658848000,
]


def count_float_ops(src: str) -> int:
    """Count any floating-point literals, true division (/), or float helpers in Python source."""
    tree = ast.parse(src)
    count = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            count += 1
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and type(node.op).__name__ == "Div":
            count += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in (
            "float",
            "complex",
            "round",
        ):
            count += 1
        elif isinstance(node, ast.Attribute) and node.attr in (
            "sqrt",
            "log",
            "log2",
            "exp",
            "pow",
            "fsum",
            "isclose",
        ):
            count += 1
    return count


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def verify_checksums(base_dir: str) -> list[str]:
    """Verify MASTER_CHECKSUMS.sha256, ignoring .git/, .lake/, and lake-manifest.json."""
    errors: list[str] = []
    manifest_path = os.path.join(base_dir, "MASTER_CHECKSUMS.sha256")
    if not os.path.isfile(manifest_path):
        return ["missing MASTER_CHECKSUMS.sha256"]
    expected: dict[str, str] = {}
    with open(manifest_path, "r", encoding="utf-8") as f:
        for lineno, raw in enumerate(f, 1):
            line = raw.rstrip("\r\n")
            if not line:
                continue
            m = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
            if not m:
                errors.append(f"MASTER_CHECKSUMS.sha256:{lineno}: malformed line")
                continue
            digest, rel = m.group(1), m.group(2)
            if rel in expected:
                errors.append(f"MASTER_CHECKSUMS.sha256:{lineno}: duplicate entry {rel}")
            expected[rel] = digest

    actual_files: set[str] = set()
    for dirpath, dirnames, filenames in os.walk(base_dir):
        dirnames[:] = sorted(d for d in dirnames if d not in (".git", ".lake"))
        for fn in sorted(filenames):
            full = os.path.join(dirpath, fn)
            rel = os.path.relpath(full, base_dir).replace(os.sep, "/")
            if rel in ("MASTER_CHECKSUMS.sha256", "lake-manifest.json"):
                continue
            actual_files.add(rel)

    for rel, want in sorted(expected.items()):
        full = os.path.join(base_dir, *rel.split("/"))
        if not os.path.isfile(full):
            errors.append(f"checksum missing file: {rel}")
            continue
        got = sha256_file(full)
        if got != want:
            errors.append(f"checksum mismatch: {rel} (got {got[:12]} != want {want[:12]})")

    extra = sorted(actual_files - set(expected))
    for rel in extra:
        errors.append(f"unexpected untracked file: {rel}")
    return errors


def strip_lean_comments(src: str) -> str:
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        ch = src[i]
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == chr(92) and j + 1 < n:
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            out.append(src[i:j])
            i = j
            continue
        if ch == "/" and i + 1 < n and src[i + 1] == "-":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src[i] == "/" and i + 1 < n and src[i + 1] == "-":
                    depth += 1
                    i += 2
                elif src[i] == "-" and i + 1 < n and src[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if ch == "-" and i + 1 < n and src[i + 1] == "-":
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_lean_hygiene(base_dir: str) -> list[str]:
    errors: list[str] = []
    banned = re.compile(
        r"\b(sorry|admit|axiom|opaque|unsafe|native_decide|implemented_by|extern|partial)\b"
    )
    for mod in LEAN_MODULES:
        src_path = os.path.join(base_dir, *mod.split("/")) + ".lean"
        if not os.path.isfile(src_path):
            errors.append(f"missing Lean file: {mod}.lean")
            continue
        raw = open(src_path, "r", encoding="utf-8").read()
        code = strip_lean_comments(raw)
        hits = sorted(set(banned.findall(code)))
        if hits:
            errors.append(f"forbidden Lean keyword(s) in {mod}.lean: {hits}")
    return errors


def build_lean_modules(base_dir: str, out_dir: str, start_idx: int = 0) -> list[str]:
    """Serial clean build (-j1) into out_dir."""
    errors: list[str] = []
    env = dict(os.environ)
    env["LEAN_PATH"] = out_dir
    for mod in LEAN_MODULES[start_idx:]:
        src = os.path.join(base_dir, *mod.split("/")) + ".lean"
        olean = os.path.join(out_dir, *mod.split("/")) + ".olean"
        os.makedirs(os.path.dirname(olean), exist_ok=True)
        r = subprocess.run(
            ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", "-o", olean, src],
            env=env,
            cwd=base_dir,
            capture_output=True,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=300,
        )
        if r.returncode != 0 or r.stdout.strip() or r.stderr.strip():
            msg = (r.stdout + "\n" + r.stderr).strip().replace("\n", " | ")
            errors.append(f"lean build failed for {mod} (rc={r.returncode}): {msg[:300]}")
            return errors
    return errors


def run_probe_and_axioms(base_dir: str, out_dir: str) -> list[str]:
    """Compile independent 20-theorem statement lock and verify zero axioms across all BalancedGrid declarations."""
    global LAST_AXIOM_FREE_DECLS
    LAST_AXIOM_FREE_DECLS = 0
    errors: list[str] = []
    probe_path = os.path.join(out_dir, "_ProbeAxioms.lean")
    with open(probe_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(PROBE_LEAN_SOURCE)
    env = dict(os.environ)
    env["LEAN_PATH"] = out_dir
    r = subprocess.run(
        ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true", probe_path],
        env=env,
        cwd=base_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300,
    )
    if r.returncode != 0 or r.stderr.strip():
        diag_lines = [
            ln.strip()
            for ln in (r.stderr + "\n" + r.stdout).splitlines()
            if ln.strip() and "does not depend on any axioms" not in ln
        ]
        msg = " | ".join(diag_lines) if diag_lines else (r.stdout + "\n" + r.stderr).strip().replace("\n", " | ")
        errors.append(f"probe failed (rc={r.returncode}): {msg[:600]}")
        return errors

    lines = [ln.strip() for ln in r.stdout.splitlines() if ln.strip()]
    expected_lines = [f"'{th}' does not depend on any axioms" for th in PUBLIC_THEOREMS]
    for want in expected_lines:
        if want not in lines:
            errors.append(f"axiom check failed: missing line {want!r}")
    for ln in lines:
        if "depends on axioms:" in ln or "sorryAx" in ln:
            errors.append(f"unexpected axiom usage: {ln}")
    decl_match = None
    for ln in lines:
        m = re.fullmatch(r"ALL_DECLS_AXIOM_FREE=([1-9][0-9]*) MODULES=([0-9]+)", ln)
        if m:
            decl_match = (int(m.group(1)), int(m.group(2)))
            break
    if decl_match is None or decl_match[1] != len(LEAN_MODULES):
        errors.append(f"all-declaration axiom sweep missing or module count mismatch: {decl_match!r}")
    else:
        LAST_AXIOM_FREE_DECLS = decl_match[0]
    return errors


def run_leanchecker(base_dir: str, out_dir: str) -> tuple[str, list[str]]:
    exe = shutil.which("leanchecker")
    if not exe:
        return "SKIPPED(not on PATH)", []
    env = dict(os.environ)
    env["LEAN_PATH"] = out_dir
    r = subprocess.run(
        [exe, "BalancedGrid"],
        env=env,
        cwd=base_dir,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=300,
    )
    if r.returncode != 0:
        msg = (r.stdout + "\n" + r.stderr).strip().replace("\n", " | ")
        return "FAIL", [f"leanchecker failed (rc={r.returncode}): {msg[:300]}"]
    return "PASS", []


# ---- Pure-integer numerical cross-verification (FloatOps = 0) ----

def s2(x: int) -> int:
    return x.bit_count()


def v2(x: int) -> int:
    if x <= 0:
        return -1
    return (x & -x).bit_length() - 1


FACT = [1]
for _k in range(1, 80):
    FACT.append(FACT[-1] * _k)


def multi(ns: tuple[int, ...]) -> int:
    r = FACT[sum(ns)]
    for a in ns:
        r //= FACT[a]
    return r


def _layer_step(cur: dict[tuple[int, ...], int], pick: int, cap: int) -> dict[tuple[int, ...], int]:
    nxt: dict[tuple[int, ...], int] = {}
    for st, c in cur.items():
        idx = [j for j in range(cap) if st[j]]
        nidx = len(idx)

        def rec(p: int, need: int, ns: list[int], mult: int) -> None:
            if p == nidx:
                if need == 0:
                    k = tuple(ns)
                    nxt[k] = nxt.get(k, 0) + c * mult
                return
            j = idx[p]
            hi = min(st[j], need)
            rem = sum(st[idx[q]] for q in range(p + 1, nidx))
            lo = max(0, need - rem)
            for a in range(lo, hi + 1):
                ns[j] -= a
                ns[j + 1] += a
                rec(p + 1, need - a, ns, mult * math.comb(st[j], a))
                ns[j] += a
                ns[j + 1] -= a

        rec(0, pick, list(st), 1)
    return nxt


def _grow(cells: int, cap: int, pick: int, steps: int) -> dict[tuple[int, ...], int]:
    cur = {tuple([cells] + [0] * cap): 1}
    for _ in range(steps):
        cur = _layer_step(cur, pick, cap)
    return cur


def B_def(m: int, n: int) -> int:
    """Direct brute-force enumeration of 2n x 2m binary matrices with row sums m and column sums n."""
    cols = [c for c in itertools.product((0, 1), repeat=2 * n) if sum(c) == n]
    return sum(
        1
        for mat in itertools.product(cols, repeat=2 * m)
        if all(sum(c[i] for c in mat) == m for i in range(2 * n))
    )


def B_dp(m: int, n: int) -> int:
    """Exact meet-in-the-middle column-transfer DP for B(m, n)."""
    if m == 0 or n == 0:
        return 1
    cur = _grow(2 * n, m, n, m)
    tot = 0
    for st, c in cur.items():
        o = multi(st)
        q, rem = divmod(c * cur[tuple(reversed(st))], o)
        if rem != 0:
            raise ArithmeticError("exact multinomial divisibility failed")
        tot += q
    return tot


def ct_pow_exact(m: int, n: int) -> int:
    """Exact constant term CT(A_m^n) = sum_u Theta(u)^2 over N = 2m - 1 variables."""
    if n == 0:
        return 1
    N = 2 * m - 1
    cur = _grow(N, n, m - 1, n)
    tot = 0
    for st, c in cur.items():
        o = multi(st)
        q, rem = divmod(c, o)
        if rem != 0:
            raise ArithmeticError("exact orbit divisibility failed")
        tot += q * q * o
    return tot


def B_norm(m: int, n: int) -> int:
    """Exact B(m, n) via first-row (2m x 2n) / first-column (2n x 2m) normalization B(m, n) = C(2n, n) * CT(A_m^n)."""
    return math.comb(2 * n, n) * ct_pow_exact(m, n)


def ct_pow_mod2k(m: int, n: int, k_bits: int) -> int:
    """Exact pure-integer computation of CT(A_m^n) mod 2^k_bits using exact forward DP + 2-adic pull."""
    N = 2 * m - 1
    pick = m - 1
    mod = 1 << k_bits
    mask = mod - 1
    fact = [1]
    for i in range(1, N + 1):
        fact.append(fact[-1] * i)

    def multi_n(ns: tuple[int, ...]) -> int:
        r = fact[N]
        for a in ns:
            r //= fact[a]
        return r

    s2_tbl = [i.bit_count() for i in range(N + 1)]
    s2_n = s2_tbl[N]
    comb_tbl = [[math.comb(c, b) for b in range(c + 1)] for c in range(N + 1)]
    v2c_tbl = [[(comb_tbl[c][b] & -comb_tbl[c][b]).bit_length() - 1 for b in range(c + 1)] for c in range(N + 1)]

    mid = max(1, n - 2)

    def step_1bucket(cur: dict[tuple[int, ...], int], step_len: int) -> dict[tuple[int, ...], int]:
        work: dict[tuple[tuple[int, ...], int, tuple[int, ...], int], int] = {
            ((), 0, st, pick): c for st, c in cur.items()
        }
        for _ in range(step_len):
            nxt: dict[tuple[tuple[int, ...], int, tuple[int, ...], int], int] = {}
            for (pref, carry, suff, need), c in work.items():
                cj = suff[0]
                rest = suff[1:]
                rem_cap = sum(rest)
                lo = max(0, need - rem_cap)
                hi = min(cj, need)
                for a in range(lo, hi + 1):
                    k = (pref + (carry + cj - a,), a, rest, need - a)
                    nxt[k] = nxt.get(k, 0) + c * comb_tbl[cj][a]
            work = nxt
        out: dict[tuple[int, ...], int] = {}
        for (pref, carry, _suff, need), c in work.items():
            if need == 0:
                st2 = pref + (carry,)
                out[st2] = out.get(st2, 0) + c
        return out

    cur_exact = {(N,): 1}
    for s in range(1, mid + 1):
        cur_exact = step_1bucket(cur_exact, s)

    th_bits = 1 if k_bits <= 2 else k_bits - 1
    th_mask = (1 << th_bits) - 1
    p_mid: dict[tuple[int, ...], int] = {}
    for st, c in cur_exact.items():
        q, rem = divmod(c, multi_n(st))
        if rem != 0:
            raise ArithmeticError("exact divisibility failed in ct_pow_mod2k")
        v = q & th_mask
        if v:
            p_mid[st] = v

    caches: list[dict[tuple[int, ...], int]] = [{} for _ in range(n + 1)]
    caches[mid] = p_mid

    def pull(step_t: int, st: tuple[int, ...], bits: int) -> int:
        if step_t == mid:
            return p_mid.get(st, 0) & ((1 << bits) - 1)
        if step_t < n:
            cached = caches[step_t].get(st)
            if cached is not None:
                return cached & ((1 << bits) - 1)
            use_bits = th_bits
        else:
            use_bits = bits
        b_last = st[step_t]
        need0 = pick - b_last
        if need0 < 0:
            if step_t < n:
                caches[step_t][st] = 0
            return 0
        suf = [0] * (step_t + 1)
        for j in range(step_t - 1, 0, -1):
            suf[j] = suf[j + 1] + st[j]
        if need0 > suf[1]:
            if step_t < n:
                caches[step_t][st] = 0
            return 0
        bmask = (1 << use_bits) - 1
        p = [0] * step_t
        tot = 0

        def rec(j: int, need: int, carry_prev: int, w: int, v2w: int) -> None:
            nonlocal tot
            if j == step_t:
                p[step_t - 1] = st[step_t - 1] - carry_prev + b_last
                pv = pull(step_t - 1, tuple(p), use_bits)
                if pv:
                    tot = (tot + w * pv) & bmask
                return
            cj = st[j]
            lo = need - suf[j + 1]
            if lo < 0:
                lo = 0
            hi = cj if cj < need else need
            cv = comb_tbl[cj]
            vv = v2c_tbl[cj]
            for b in range(lo, hi + 1):
                nv = v2w + vv[b]
                if nv >= use_bits:
                    continue
                p[j - 1] = st[j - 1] - carry_prev + b
                rec(j + 1, need - b, b, (w * cv[b]) & bmask, nv)

        rec(1, need0, 0, 1, 0)
        if step_t < n:
            caches[step_t][st] = tot
        return tot & ((1 << bits) - 1)

    max_w = s2_n + k_bits - 1
    total_sum = n * pick
    ct_mod = 0

    def enum_st(j: int, rem_c: int, rem_s: int, rem_w: int, acc: list[int]) -> None:
        nonlocal ct_mod
        if j == n:
            if rem_s == n * rem_c and s2_tbl[rem_c] <= rem_w:
                st = tuple(acc) + (rem_c,)
                v_m = sum(s2_tbl[c] for c in st) - s2_n
                rem_b = k_bits - v_m
                need_b = 1 if rem_b <= 2 else rem_b - 1
                th = pull(n, st, need_b)
                if th:
                    ct_mod = (ct_mod + (multi_n(st) & mask) * th * th) & mask
            return
        lo = max(0, (j + 1) * rem_c - rem_s)
        hi = min(rem_c, (n * rem_c - rem_s) // (n - j))
        for c in range(lo, hi + 1):
            w = s2_tbl[c]
            if w <= rem_w:
                acc.append(c)
                enum_st(j + 1, rem_c - c, rem_s - j * c, rem_w - w, acc)
                acc.pop()

    enum_st(0, N, total_sum, max_w, [])
    return ct_mod


def _pmul(p: dict[tuple[int, ...], int], q: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    r: dict[tuple[int, ...], int] = {}
    for a, ca in p.items():
        for b, cb in q.items():
            k = tuple(x + y for x, y in zip(a, b))
            r[k] = r.get(k, 0) + ca * cb
    return r


def _padd(p: dict[tuple[int, ...], int], q: dict[tuple[int, ...], int]) -> dict[tuple[int, ...], int]:
    r = dict(p)
    for k, c in q.items():
        r[k] = r.get(k, 0) + c
    return {k: c for k, c in r.items() if c}


def _dil(p: dict[tuple[int, ...], int], t: int) -> dict[tuple[int, ...], int]:
    return {tuple(t * x for x in k): c for k, c in p.items()}


def _ctp(p: dict[tuple[int, ...], int], q: dict[tuple[int, ...], int]) -> int:
    return sum(c * q.get(tuple(-x for x in k), 0) for k, c in p.items())


def _poly_e(m: int) -> dict[tuple[int, ...], int]:
    N = 2 * m - 1
    return {tuple(1 if i in s else 0 for i in range(N)): 1 for s in itertools.combinations(range(N), m - 1)}


def _frob_kfs(
    e_poly: dict[tuple[int, ...], int], top: int
) -> tuple[list[dict[tuple[int, ...], int]], list[dict[tuple[int, ...], int]]]:
    mon = [k for k, c in e_poly.items() for _ in range(c)]
    k0: dict[tuple[int, ...], int] = {}
    for a, b in itertools.combinations(mon, 2):
        k = tuple(x + y for x, y in zip(a, b))
        k0[k] = k0.get(k, 0) + 1
    s_list = [e_poly]
    k_list = [k0]
    for i in range(top):
        s_list.append(_pmul(s_list[-1], s_list[-1]))
        if i + 1 < top:
            sq = {k: c * (1 << i) for k, c in _pmul(k_list[-1], k_list[-1]).items()}
            k_list.append(_padd(_pmul(_dil(s_list[i], 2), k_list[-1]), sq))
    return s_list, k_list


def run_numerical_checks(plant: str | None = None) -> tuple[int, list[str]]:
    """Run pure-integer numerical cross-checks (N1..N4)."""
    checks = 0
    errors: list[str] = []

    def expect(tag: str, cond: bool, msg: str) -> None:
        nonlocal checks
        checks += 1
        if not cond:
            errors.append(f"{tag}: {msg}")

    # N1: Small grids brute-force == DP == normalized CT, and transpose symmetry
    for m, n in [(1, 1), (1, 2), (2, 1), (2, 2), (1, 3), (3, 1), (2, 3), (3, 2)]:
        d0 = B_def(m, n)
        d1 = B_dp(m, n)
        d2 = B_norm(m, n)
        expect("N1", d0 == d1 == d2, f"B({m},{n}) def={d0} dp={d1} norm={d2}")
        expect("N1", v2(d1) == s2(m) * s2(n), f"v2(B({m},{n}))={v2(d1)}")

    for m, n in [(3, 3), (3, 5), (5, 3), (4, 5), (5, 4), (6, 3), (3, 6), (6, 5), (5, 6), (6, 6), (7, 6)]:
        d1 = B_dp(m, n)
        d2 = B_norm(m, n)
        expect("N1", d1 == d2, f"B_dp==B_norm ({m},{n})")
        expect("N1", v2(d1) == s2(m) * s2(n), f"v2(B({m},{n}))={v2(d1)}")

    # N2: Exact B(6, n) for n = 0..9 vs OEIS A172558, and all 40 A172558 valuations
    for n in range(0, 10):
        val_dp = B_dp(6, n)
        val_norm = B_norm(6, n)
        oeis_val = OEIS_A172558[n] + (1 if plant == "b67" and n == 7 else 0)
        expect("N2", val_dp == val_norm == oeis_val, f"B(6,{n}) dp/norm/OEIS A172558 mismatch")
    expect("N2", B_dp(6, 7) == B_dp(7, 6), "transpose symmetry B(6,7) == B(7,6)")
    expect("N2", v2(OEIS_A172558[7] + (1 if plant == "b67" else 0)) == 6, "v2(B(6,7)) == 6")
    for n, val in enumerate(OEIS_A172558):
        expect("N2", v2(val) == 2 * s2(n), f"OEIS A172558[{n}] v2={v2(val)} != 2*s2({n})")

    # N3: Pure-integer mod-512 verification of (6, 7), (10, 7), (12, 7), and (18, 7)
    c14_7 = math.comb(14, 7)
    b67_mod512 = (c14_7 * ct_pow_mod2k(6, 7, 6)) & 511
    expect("N3", b67_mod512 == (OEIS_A172558[7] & 511), f"B(6,7) mod 512={b67_mod512}")
    for m in (10, 12, 18):
        bm7_mod512 = (c14_7 * ct_pow_mod2k(m, 7, 6)) & 511
        want_v = 6 + (1 if plant == "b187" and m == 18 else 0)
        expect("N3", bm7_mod512 != 0 and v2(bm7_mod512) == want_v, f"B({m},7) mod 512={bm7_mod512} v2={v2(bm7_mod512)}")
        if m == 18:
            expect("N3", bm7_mod512 == 64, f"B(18,7) mod 512={bm7_mod512} != 64")

    # N4: Frobenius folding and exact CT congruence checks
    for m, top in [(2, 3), (3, 2)]:
        e_poly = _poly_e(m)
        s_list, k_list = _frob_kfs(e_poly, top)
        for i in range(top):
            rhs = _padd(_dil(s_list[i], 2), {k: c * (1 << (i + 1)) for k, c in k_list[i].items()})
            expect("N4", s_list[i + 1] == rhs, f"Frobenius step m={m} i={i}")

    e3 = _poly_e(3)
    a3 = _pmul(e3, _dil(e3, -1))
    one5 = {(0, 0, 0, 0, 0): 1}
    pows = [one5]
    for _ in range(7):
        pows.append(_pmul(pows[-1], a3))
    cts = [_ctp(p, one5) for p in pows]
    for n in range(1, 8):
        e = n.bit_length() - 1
        r = n - (1 << e)
        mod = 1 << (s2(n) + 1)
        expect("N4", (cts[n] - cts[1] * cts[r]) % mod == 0, f"CT congruence m=3 n={n}")
        expect("N4", v2(cts[n]) == s2(n), f"v2(CT(A_3^{n}))={v2(cts[n])}")

    return checks, errors


def _make_lean_mutant_copy(base_dir: str, built_oleans: str, dest_dir: str) -> tuple[str, str]:
    src_copy = os.path.join(dest_dir, "src")
    olean_copy = os.path.join(dest_dir, "oleans")
    shutil.copytree(
        base_dir,
        src_copy,
        ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "lake-manifest.json"),
    )
    shutil.copytree(built_oleans, olean_copy)
    return src_copy, olean_copy


def _remove_oleans_from(olean_dir: str, start_idx: int) -> None:
    for mod in LEAN_MODULES[start_idx:]:
        p = os.path.join(olean_dir, *mod.split("/")) + ".olean"
        if os.path.exists(p):
            os.remove(p)


def run_force_fail(base_dir: str, fo: int) -> int:
    """Negative-control mutant suite: every mutant must fail; returns EXIT=1 if all caught, else 3."""
    t0 = time.monotonic_ns()
    tmp_root = tempfile.mkdtemp(prefix="bg_ff_")
    try:
        # Build clean baseline .oleans once so Lean mutants test genuine recompilation swiftly
        base_oleans = os.path.join(tmp_root, "base_oleans")
        os.makedirs(base_oleans, exist_ok=True)
        base_errs = build_lean_modules(base_dir, base_oleans)
        if base_errs:
            print("BASELINE_FAIL", base_errs[0])
            print("EXIT=2")
            return 2

        results: list[tuple[str, bool, str]] = []

        # M1: Checksum tamper
        d1 = os.path.join(tmp_root, "m1")
        shutil.copytree(
            base_dir,
            d1,
            ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "lake-manifest.json"),
        )
        with open(os.path.join(d1, "README.md"), "ab") as f:
            f.write(b" ")
        e1 = verify_checksums(d1)
        results.append(("M1_checksum_tamper", bool(e1), (e1 or ["MISSED"])[0]))

        # M2: sorry injection into Main.lean
        d2 = os.path.join(tmp_root, "m2")
        s2_dir, o2_dir = _make_lean_mutant_copy(base_dir, base_oleans, d2)
        main_p = os.path.join(s2_dir, "BalancedGrid", "Main.lean")
        txt = open(main_p, "r", encoding="utf-8").read()
        old = "  bhattacharya_s2_eq_two _ n (s2_two_pow a b h)"
        assert old in txt
        open(main_p, "w", encoding="utf-8", newline="\n").write(txt.replace(old, "  sorry", 1))
        idx_main = LEAN_MODULES.index("BalancedGrid/Main")
        _remove_oleans_from(o2_dir, idx_main)
        e2 = scan_lean_hygiene(s2_dir) + build_lean_modules(s2_dir, o2_dir, idx_main)
        results.append(("M2_sorry_inject", bool(e2), (e2 or ["MISSED"])[0]))

        # M3: Custom axiom injection into Main.lean (must compile, then be caught by hygiene AND #print axioms)
        d3 = os.path.join(tmp_root, "m3")
        s3_dir, o3_dir = _make_lean_mutant_copy(base_dir, base_oleans, d3)
        main_p = os.path.join(s3_dir, "BalancedGrid", "Main.lean")
        txt = open(main_p, "r", encoding="utf-8").read()
        inj = (
            "axiom injected_ax : ∀ a b n : Nat, b < a → V2 (B (2 ^ a + 2 ^ b) n) (2 * s2 n)\n"
            "theorem bhattacharya_two_pow (a b n : Nat) (h : b < a) : V2 (B (2 ^ a + 2 ^ b) n) (2 * s2 n) :=\n"
            "  injected_ax a b n h"
        )
        orig_def = (
            "theorem bhattacharya_two_pow (a b n : Nat) (h : b < a) : V2 (B (2 ^ a + 2 ^ b) n) (2 * s2 n) :=\n"
            "  bhattacharya_s2_eq_two _ n (s2_two_pow a b h)"
        )
        assert orig_def in txt
        open(main_p, "w", encoding="utf-8", newline="\n").write(txt.replace(orig_def, inj, 1))
        _remove_oleans_from(o3_dir, idx_main)
        b3 = build_lean_modules(s3_dir, o3_dir, idx_main)
        ax3 = run_probe_and_axioms(s3_dir, o3_dir) if not b3 else []
        hy3 = scan_lean_hygiene(s3_dir)
        caught3 = (not b3) and bool(hy3) and any("injected_ax" in x for x in ax3)
        results.append(("M3_custom_axiom", caught3, (ax3 or b3 or ["MISSED"])[0]))

        # M4: Standard propext injection (no `axiom` keyword; must compile cleanly and be caught by #print axioms)
        d4 = os.path.join(tmp_root, "m4")
        s4_dir, o4_dir = _make_lean_mutant_copy(base_dir, base_oleans, d4)
        main_p = os.path.join(s4_dir, "BalancedGrid", "Main.lean")
        txt = open(main_p, "r", encoding="utf-8").read()
        orig_c6 = (
            "theorem bhattacharya_col6 (n : Nat) : V2 (B 6 n) (2 * s2 n) :=\n"
            "  bhattacharya_two_pow 2 1 n (Nat.lt_succ_self 1)"
        )
        prop_c6 = (
            "theorem bhattacharya_col6 (n : Nat) : V2 (B 6 n) (2 * s2 n) :=\n"
            "  (propext (Iff.intro (fun h => h) (fun h => h)) : "
            "(V2 (B 6 n) (2 * s2 n)) = (V2 (B 6 n) (2 * s2 n))) ▸\n"
            "    bhattacharya_two_pow 2 1 n (Nat.lt_succ_self 1)"
        )
        assert orig_c6 in txt
        open(main_p, "w", encoding="utf-8", newline="\n").write(txt.replace(orig_c6, prop_c6, 1))
        _remove_oleans_from(o4_dir, idx_main)
        b4 = build_lean_modules(s4_dir, o4_dir, idx_main)
        ax4 = run_probe_and_axioms(s4_dir, o4_dir) if not b4 else []
        caught4 = (not b4) and any("propext" in x for x in ax4)
        results.append(("M4_propext_axiom", caught4, (ax4 or b4 or ["MISSED"])[0]))

        # M5: Weakened theorem statement (must compile library cleanly, then be caught by independent probe)
        d5 = os.path.join(tmp_root, "m5")
        s5_dir, o5_dir = _make_lean_mutant_copy(base_dir, base_oleans, d5)
        main_p = os.path.join(s5_dir, "BalancedGrid", "Main.lean")
        txt = open(main_p, "r", encoding="utf-8").read()
        orig_c6_block = (
            "theorem bhattacharya_col6 (n : Nat) : V2 (B 6 n) (2 * s2 n) :=\n"
            "  bhattacharya_two_pow 2 1 n (Nat.lt_succ_self 1)\n\n"
            "/-- Concrete small-gap cell `(6, 7)`: `v_2(B(6, 7)) = 6`. -/\n"
            "theorem bhattacharya_6_7 : V2 (B 6 7) 6 := bhattacharya_col6 7"
        )
        weak_c6_block = (
            "theorem bhattacharya_col6 (n : Nat) (_hn : 1 ≤ n) : V2 (B 6 n) (2 * s2 n) :=\n"
            "  bhattacharya_two_pow 2 1 n (Nat.lt_succ_self 1)\n\n"
            "/-- Concrete small-gap cell `(6, 7)`: `v_2(B(6, 7)) = 6`. -/\n"
            "theorem bhattacharya_6_7 : V2 (B 6 7) 6 := bhattacharya_col6 7 (Nat.succ_pos 6)"
        )
        assert orig_c6_block in txt
        open(main_p, "w", encoding="utf-8", newline="\n").write(txt.replace(orig_c6_block, weak_c6_block, 1))
        _remove_oleans_from(o5_dir, idx_main)
        b5 = build_lean_modules(s5_dir, o5_dir, idx_main)
        ax5 = run_probe_and_axioms(s5_dir, o5_dir) if not b5 else []
        caught5 = (not b5) and bool(ax5)
        results.append(("M5_weaken_theorem", caught5, (ax5 or b5 or ["MISSED"])[0]))

        # M6: Definition tamper in Defs.lean
        d6 = os.path.join(tmp_root, "m6")
        s6_dir, o6_dir = _make_lean_mutant_copy(base_dir, base_oleans, d6)
        defs_p = os.path.join(s6_dir, "BalancedGrid", "Defs.lean")
        txt = open(defs_p, "r", encoding="utf-8").read()
        old_b = "def B (m n : Nat) : Nat :=\n"
        assert old_b in txt
        # Perturb B definition cleanly by returning 0 + 1 + original
        txt_mut = txt.replace(old_b, "def B (m n : Nat) : Nat :=\n  1 + ", 1)
        open(defs_p, "w", encoding="utf-8", newline="\n").write(txt_mut)
        idx_defs = LEAN_MODULES.index("BalancedGrid/Defs")
        _remove_oleans_from(o6_dir, idx_defs)
        e6 = build_lean_modules(s6_dir, o6_dir, idx_defs)
        if not e6:
            e6 = run_probe_and_axioms(s6_dir, o6_dir)
        results.append(("M6_tamper_def", bool(e6), (e6 or ["MISSED"])[0]))

        # M7: Numerical B(6,7) tamper
        _, e7 = run_numerical_checks(plant="b67")
        results.append(("M7_num_b67_tamper", bool(e7), (e7 or ["MISSED"])[0]))

        # M8: Numerical B(18,7) tamper
        _, e8 = run_numerical_checks(plant="b187")
        results.append(("M8_num_b187_tamper", bool(e8), (e8 or ["MISSED"])[0]))

        # M9: FloatOps AST scanner tamper
        fo_mut = count_float_ops("x = 1 / 2\n")
        results.append(("M9_float_op_tamper", fo_mut > 0, f"detected FloatOps={fo_mut}"))

        # M10: Auxiliary unlisted lemma using funext (must compile & pass static scan, then be caught by all-decl sweep)
        d10 = os.path.join(tmp_root, "m10")
        s10_dir, o10_dir = _make_lean_mutant_copy(base_dir, base_oleans, d10)
        main_p = os.path.join(s10_dir, "BalancedGrid", "Main.lean")
        txt = open(main_p, "r", encoding="utf-8").read()
        marker = "end BalancedGrid"
        assert txt.rstrip().endswith(marker)
        aux_funext = (
            "theorem aux_funext_probe : (fun x : Nat => x + 0) = (fun x : Nat => x) :=\n"
            "  funext (fun _ => rfl)\n\n"
            "end BalancedGrid"
        )
        open(main_p, "w", encoding="utf-8", newline="\n").write(txt.replace(marker, aux_funext, 1))
        _remove_oleans_from(o10_dir, idx_main)
        b10 = build_lean_modules(s10_dir, o10_dir, idx_main)
        hy10 = scan_lean_hygiene(s10_dir)
        ax10 = run_probe_and_axioms(s10_dir, o10_dir) if not b10 else []
        caught10 = (not b10) and (not hy10) and any("aux_funext_probe" in x for x in ax10)
        results.append(("M10_aux_funext_axiom", caught10, (ax10 or b10 or hy10 or ["MISSED"])[0]))

        caught = sum(1 for _, ok, _ in results if ok)
        missed = len(results) - caught
        for name, ok, detail in results:
            print(f"MUTANT {name:20s} {'CAUGHT' if ok else 'MISSED'} | {detail[:120]}")
        elapsed_ms = (time.monotonic_ns() - t0) // 1000000
        print(f"PLANTS={len(results)} CAUGHT={caught} MISSED={missed} FloatOps={fo} ms={elapsed_ms}")
        code = 1 if (missed == 0 and fo == 0) else 3
        print(f"EXIT={code}")
        return code
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def main(argv: list[str]) -> int:
    for _stream in (sys.stdout, sys.stderr):
        if hasattr(_stream, "reconfigure"):
            _stream.reconfigure(errors="replace")
    t0 = time.monotonic_ns()
    self_src = open(os.path.abspath(__file__), "r", encoding="utf-8").read()
    fo = count_float_ops(self_src)

    if "--force-fail" in argv:
        return run_force_fail(ROOT, fo)

    bad: list[str] = []

    if fo != 0:
        bad.append(f"FloatOps={fo} (expected 0)")

    # 1. Checksums
    ck_errs = verify_checksums(ROOT)
    bad.extend(ck_errs)
    print(f"[1/5] MASTER_CHECKSUMS.sha256: {'PASS' if not ck_errs else 'FAIL'} (errors={len(ck_errs)})")

    # 2. Lean static hygiene + serial build
    hy_errs = scan_lean_hygiene(ROOT)
    bad.extend(hy_errs)
    tmp_out = tempfile.mkdtemp(prefix="bg_verify_")
    try:
        t_lean = time.monotonic_ns()
        bld_errs = build_lean_modules(ROOT, tmp_out)
        bad.extend(bld_errs)
        dt_lean_ms = (time.monotonic_ns() - t_lean) // 1000000
        print(
            f"[2/5] Lean 4 serial build ({len(LEAN_MODULES)} modules, -j1): "
            f"{'PASS' if not (hy_errs or bld_errs) else 'FAIL'} ({dt_lean_ms} ms)"
        )

        # 3. Independent statement probe + zero axioms
        if not bld_errs:
            ax_errs = run_probe_and_axioms(ROOT, tmp_out)
            bad.extend(ax_errs)
            print(
                f"[3/5] Statement lock ({len(PUBLIC_THEOREMS)}/20 theorems) & all-declaration zero-axiom check "
                f"(decls={LAST_AXIOM_FREE_DECLS}, axioms=[]): {'PASS' if not ax_errs else 'FAIL'}"
            )

            # 4. External kernel checker (leanchecker)
            lc_status, lc_errs = run_leanchecker(ROOT, tmp_out)
            bad.extend(lc_errs)
            print(f"[4/5] External kernel checker (leanchecker): {lc_status}")
        else:
            print("[3/5] Statement lock & #print axioms: SKIPPED (build failed)")
            print("[4/5] External kernel checker (leanchecker): SKIPPED (build failed)")
    finally:
        shutil.rmtree(tmp_out, ignore_errors=True)

    # 5. Pure-integer numerical cross-verification
    t_num = time.monotonic_ns()
    num_checks, num_errs = run_numerical_checks()
    bad.extend(num_errs)
    dt_num_ms = (time.monotonic_ns() - t_num) // 1000000
    print(
        f"[5/5] Pure-integer numerical cross-checks (OEIS A172558, B(6,7), B(18,7)): "
        f"{'PASS' if not num_errs else 'FAIL'} (checks={num_checks}, {dt_num_ms} ms)"
    )

    for err in bad[:20]:
        print("BAD:", err)

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    code = 0 if (not bad and fo == 0) else 1
    print(f"CHECKS={num_checks} FloatOps={fo} BAD={len(bad)} ms={elapsed_ms} EXIT={code}")
    return code


if __name__ == "__main__":
    try:
        sys.exit(main(sys.argv[1:]))
    except Exception as exc:
        print(f"VERIFIER_ERROR: {type(exc).__name__}: {exc}")
        print("EXIT=2")
        sys.exit(2)
