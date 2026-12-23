#!/usr/bin/env python3
"""Generate and exactly check the S0410 arbitrary-field rank certificates."""

from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "KiwiLean" / "S0410" / "Ranks"

EXPECTED = (1, 3, 6, 10, 15, 21, 23, 18, 10, 4)
PIVOTS = {
    0: [0],
    1: [0, 1, 2],
    2: [0, 1, 2, 3, 4, 5],
    3: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9],
    4: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14],
    5: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
    6: [0, 1, 2, 3, 4, 5, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 26, 27],
    7: [0, 1, 2, 3, 5, 12, 13, 16, 18, 19, 20, 21, 22, 26, 27, 29, 32, 34],
    8: [1, 2, 3, 14, 21, 22, 25, 31, 38, 41],
    9: [2, 3, 24, 48],
}
ROWS = {
    0: [0],
    1: [1, 0, 2],
    2: [2, 1, 0, 5, 4, 3],
    3: [3, 2, 1, 0, 8, 7, 6, 5, 4, 9],
    4: [3, 2, 1, 0, 10, 15, 9, 8, 7, 6, 5, 4, 14, 12, 11],
    5: [3, 2, 1, 0, 11, 10, 21, 20, 9, 8, 7, 19, 6, 5, 4, 18, 17, 14, 16, 13, 12],
    6: [3, 2, 1, 0, 11, 10, 22, 9, 8, 7, 21, 20, 6, 5, 4, 19, 18, 15, 17, 16, 14, 13, 12],
    7: [14, 2, 1, 0, 8, 7, 6, 17, 5, 4, 3, 16, 15, 13, 12, 11, 10, 9],
    8: [8, 1, 0, 4, 3, 2, 9, 7, 6, 5],
    9: [3, 0, 1, 2],
}
TOPS = ((0, 3, 6), (2, 5, 2), (6, 3, 0))
BINS = ((4, 1, 4), (0, 2, 7))


def triples(d):
    return [(a, b, d - a - b) for a in range(d + 1) for b in range(d - a + 1)]


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def values(a):
    return (int(a == TOPS[0]), int(a == TOPS[1]), int(a == TOPS[2]), int(a in BINS))


def row_vector(r, i, b):
    return tuple(values(add(a, b))[i] for a in triples(r))


def exact_rank(rows):
    basis = {}
    for source in rows:
        row = {j: Fraction(v) for j, v in enumerate(source) if v}
        while row:
            pivot = min(row)
            if pivot not in basis:
                scale = row[pivot]
                basis[pivot] = {j: v / scale for j, v in row.items()}
                break
            scale = row[pivot]
            for j, v in basis[pivot].items():
                row[j] = row.get(j, Fraction(0)) - scale * v
                if not row[j]:
                    del row[j]
    return len(basis)


def exponent(a):
    return f"⟨![{a[0]},{a[1]},{a[2]}], by decide⟩"


def row_label(label):
    i, b = label
    return f"({i}, {exponent(b)})"


def key(label):
    i, b = label
    return f"({i}, ⟨{b[0]},{b[1]},{b[2]}⟩)"


def cert_expr(cert):
    if cert is None:
        return ".zero"
    if len(cert) == 1:
        return f".single {cert[0]}"
    return f".pair {cert[0]} {cert[1]}"


def build_degree(r):
    n = EXPECTED[r]
    cols = triples(r)
    data = {}
    for i in range(4):
        for b in triples(9 - r):
            vector = row_vector(r, i, b)
            if any(vector):
                data.setdefault(vector, (i, b))
    items = list(data.items())
    assert len(PIVOTS[r]) == len(ROWS[r]) == n
    selected_indices = ROWS[r]
    selected = [items[j] for j in selected_indices]
    selected_vectors = [v for v, _ in selected]
    assert len(set(selected_vectors)) == n
    pivots = [cols[j] for j in PIVOTS[r]]

    for i in range(n):
        diagonal = selected_vectors[i][PIVOTS[r][i]]
        assert diagonal == 1, (r, "diagonal", i, diagonal)
        for j in range(i + 1, n):
            assert selected_vectors[i][PIVOTS[r][j]] == 0, (r, "lower", i, j)
    assert exact_rank(selected_vectors) == n
    assert exact_rank([v for v, _ in items]) == n

    selected_positions = {v: i for i, v in enumerate(selected_vectors)}
    certificates = {}
    for vector, label in items:
        if vector in selected_positions:
            certificates[vector] = (selected_positions[vector],)
            continue
        found = None
        for i in range(n):
            for j in range(i, n):
                if tuple(selected_vectors[i][k] + selected_vectors[j][k] for k in range(len(cols))) == vector:
                    found = (i, j)
                    break
            if found is not None:
                break
        assert found is not None, (r, "uncertified", label, vector)
        certificates[vector] = found

    for i in range(4):
        for b in triples(9 - r):
            vector = row_vector(r, i, b)
            if not any(vector):
                continue
            cert = certificates[vector]
            rebuilt = [0] * len(cols)
            for j in cert:
                rebuilt = [rebuilt[k] + selected_vectors[j][k] for k in range(len(cols))]
            assert tuple(rebuilt) == vector, (r, "bad certificate", i, b)

    table = []
    for i in range(4):
        for b in triples(9 - r):
            vector = row_vector(r, i, b)
            if any(vector):
                table.append(f"    ({key((i, b))}, {cert_expr(certificates[vector])})")
    rho = ", ".join(row_label(label) for _, label in selected)
    pi = ", ".join(exponent(a) for a in pivots)
    table_source = ",\n".join(table)
    if r == 0:
        lower_nat_proof = "intro i j hij\n  change i < j at hij\n  omega"
        diag_nat_proof = "fin_cases i; decide +kernel"
    else:
        lower_nat_proof = "intro i j hij\n  change i < j at hij\n  fin_cases i <;> fin_cases j <;> (try norm_num at hij) <;> decide +kernel"
        diag_nat_proof = "fin_cases i <;> decide +kernel"

    return f"""module

public import KiwiLean.S0410.RankCommon
public import KiwiLean.S0410.ExponentEnum

@[expose] public section

namespace KiwiLean.S0410.Ranks.Rank{r}

open KiwiLean.S0410 RankCommon ExponentEnum Level PolynomialBasis VectorMatrix

noncomputable section

variable {{K : Type*}} [Field K]

local instance (d : ℕ) : Fintype (E d) := exponentFintype d

abbrev Row := Fin 4 × E {9-r}

def A : Matrix Row (E {r}) K :=
  traceMatrix (show {r} ≤ 9 by decide) (midValues (K:=K))

def A0 : Matrix Row (E {r}) ℕ :=
  fun (i, b) a => midValuesNat (exponentSum (show {r} ≤ 9 by decide) a b) i

theorem A_eq_cast : A (K:=K) = A0.map (fun n => (n : K)) := by
  ext ⟨i, b⟩ a
  rfl

def ρ : Fin {n} → Row :=
  ![{rho}]

def π : Fin {n} → E {r} :=
  ![{pi}]

def rowKey (x : Row) : Fin 4 × Triple :=
  (x.1, Triple.ofFun x.2.val)

def certTable : List ((Fin 4 × Triple) × RowCert {n}) := [
{table_source}
]

def cert (x : Row) : RowCert {n} :=
  lookupCert certTable (rowKey x)

theorem cert_ok_nat (x : Row) :
    A0.row x = evalCert (fun i => A0.row (ρ i)) (cert x) := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> fin_cases b <;> decide +kernel

theorem cert_ok (x : Row) :
    (A (K:=K)).row x = evalCert (fun i => (A (K:=K)).row (ρ i)) (cert x) := by
  rw [A_eq_cast]
  change (fun a => (A0.row x a : K)) =
    evalCert (fun i a => (A0.row (ρ i) a : K)) (cert x)
  rw [cert_ok_nat]
  exact natCast_evalCert (fun i => A0.row (ρ i)) (cert x)

theorem pivot_lower_nat : (A0.submatrix ρ π).IsLowerTriangular := by
  {lower_nat_proof}

theorem pivot_lower : ((A (K:=K)).submatrix ρ π).IsLowerTriangular := by
  intro i j hij
  have h := pivot_lower_nat (i:=i) (j:=j) hij
  rw [A_eq_cast]
  change ((A0.submatrix ρ π i j : ℕ) : K) = 0
  rw [h]
  simp

theorem pivot_diag_nat (i : Fin {n}) : A0.submatrix ρ π i i = 1 := by
  {diag_nat_proof}

theorem pivot_diag (i : Fin {n}) : (A (K:=K)).submatrix ρ π i i = 1 := by
  rw [A_eq_cast]
  change ((A0.submatrix ρ π i i : ℕ) : K) = 1
  rw [pivot_diag_nat]
  simp

theorem rank_eq : (A (K:=K)).rank = {n} :=
  rank_eq_of_cert_pivot (A (K:=K)) ρ π cert cert_ok pivot_lower pivot_diag

end

end KiwiLean.S0410.Ranks.Rank{r}
"""


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    for r in range(10):
        source = build_degree(r)
        (OUT / f"Rank{r}.lean").write_text(source)
        print(f"Rank{r}: exact checks passed; wrote {OUT / f'Rank{r}.lean'}")


if __name__ == "__main__":
    main()
