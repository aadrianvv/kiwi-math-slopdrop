#!/usr/bin/env python3
"""Regression tests for MSC subject navigation and stable contribution IDs."""
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import build_readme
import build_subjects


class SubjectsTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "integration").mkdir()
        for name in (build_subjects.CODES, build_subjects.LOOKUP):
            shutil.copyfile(build_subjects.ROOT / name, self.root / name)

    def metadata(self, text):
        (self.root / build_subjects.SUBJECTS).write_text(
            "id\tprimary_msc\tsecondary_msc\tclassification_status\n" + text,
            encoding="utf8")

    def test_exact_codes_and_longest_prefix(self):
        codes, mapping, fields = build_subjects.load_taxonomy(self.root)
        self.assertEqual(len([s for s in codes if len(s) == 2]), 63)
        for code in codes:
            self.assertIn(build_subjects.field_for(code, codes, mapping), fields)
        for code, field in [
            ("05", "enumerative-combinatorics"),
            ("05B", "posets-set-systems-matroids"),
            ("05B45", "convex-discrete-geometry"),
            ("11B34", "additive-combinatorics"),
            ("11B39", "number-theory"),
            ("60D05", "stochastic-geometry"),
            ("52A22", "stochastic-geometry"),
            ("52A23", "convex-discrete-geometry"),
            ("05D10", "graph-extremal"),
            ("05D05", "posets-set-systems-matroids"),
        ]:
            self.assertEqual(build_subjects.field_for(code, codes, mapping), field)
        for bad in ["02", "60Z", "60D06", "05B00", "11Bxx", "99999"]:
            with self.assertRaises(ValueError):
                build_subjects.field_for(bad, codes, mapping)

    def test_metadata_coverage_and_no_double_count(self):
        rows = [dict(id="R001", project_part="", rank="1", tier="1",
                     contribution="An example", path="test.md", status="⬜", novelty=""),
                dict(id="S0001", project_part="P8a", rank="2", tier="1",
                     contribution="A new example", path="test2.md", status="⬜", novelty="")]
        self.metadata("R001\t60G\t05C10 05C12\tassigned\nS0001\t\t\tunclassified\n")
        generated, table = build_subjects.render_subject_pages(rows, self.root)
        self.assertIn("| **Total** | **2** | 0 | 1 |", table)
        graph = generated[build_subjects.DEST + "/graph-extremal.md"]
        self.assertEqual(graph.count("An example"), 1)
        self.assertIn("0 primary contributions", graph)
        self.assertEqual(rows[1]["rank"], "2")
        for bad in [
            "R001\t60Z\t\tassigned\nS0001\t\t\tunclassified\n",
            "R001\t60G\t\tassigned\n",
            "R001\t60G\t60G\tassigned\nS0001\t\t\tunclassified\n",
            "R001\t60G\t\tunclassified\nS0001\t\t\tunclassified\n",
            "R001\t60G\t\tassigned\nR001\t60G\t\tassigned\n",
        ]:
            self.metadata(bad)
            with self.assertRaises(ValueError):
                build_subjects.load_subjects(rows, self.root)

    def test_stable_s_ids_and_retained_project_chapters(self):
        fld = "Graphs, algorithms and games"
        rows = [
            dict(id="R013", project_part="P1a", field=fld,
                 catalog_id="P1", shelf="projects",
                 path="results/graphs-and-algorithms/r013-retained/PROOF.md"),
            dict(id="S0001", project_part="P1b", field=fld,
                 catalog_id="P1", shelf="projects",
                 path="results/graphs-and-algorithms/s0001-retained/PROOF.md"),
            dict(id="S0002", project_part="P1c", field=fld,
                 catalog_id="P1", shelf="projects", path="projects/project/new.md"),
            dict(id="S0003", project_part="", field=fld,
                 catalog_id="S0003", shelf="results",
                 path="results/graphs-and-algorithms/s0003-direct/PROOF.md"),
        ]
        for row in rows:
            path = self.root / row["path"]
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text("# Test\n")
        retained = self.root / "integration/retained-chapters.tsv"
        retained.write_text("id\tproject\tpath\n" + "".join(
            f"{r['id']}\t{r['catalog_id']}\t{r['path']}\n" for r in rows[:2]))
        with patch.object(build_readme, "ROOT", self.root):
            build_readme.validate_proof_paths(rows,
                {"P1": "projects/project/README.md", "S0003": rows[-1]["path"]})
        by_id = {r["id"]: r for r in rows}
        self.assertEqual(build_readme.public_text("R013 / S0001 / S0002 / S0003", by_id),
                         "P1a / P1b / P1c / S0003")


if __name__ == "__main__":
    unittest.main()
