"""Regression cases for release failures. Run with python3 -B -O scripts/test_release.py."""
import json
import tomllib
import unittest

import check_release as c


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.cff = c.read("CITATION.cff")
        self.zen = json.loads(c.read(".zenodo.json"))
        self.lake = tomllib.loads(c.read("lakefile.toml"))
        self.version = c.read("VERSION").strip().removeprefix("v")

    def check_metadata(self, tag=None):
        c.metadata(self.version, self.cff, self.zen, self.lake, tag)

    def test_version(self):
        self.check_metadata("v" + self.version)
        self.zen["version"] = "0.0.0-invalid"
        with self.assertRaisesRegex(ValueError, "versions"):
            self.check_metadata()

    def test_identity(self):
        self.zen["related_identifiers"].append({"identifier": "swh:1:snp:old",
                                                "relation": "isIdenticalTo"})
        with self.assertRaisesRegex(ValueError, "archive identity"):
            self.check_metadata()

    def test_tag(self):
        with self.assertRaisesRegex(ValueError, "tag"):
            self.check_metadata("v0.0.0-invalid")

    def test_signatures(self):
        challenge = c.read("Challenge.lean")
        solution = c.read("Solution.lean")
        c.same_statements(challenge, solution, c.TARGETS)
        with self.assertRaisesRegex(ValueError, "signatures"):
            c.same_statements(challenge, solution.replace("137 * r", "138 * r"), c.TARGETS)

    def test_reports(self):
        good = "'A' depends on axioms: [propext,\n Classical.choice]\n"
        c.reports(good, ["A"])
        for bad in ("", good * 2, good.replace("propext", "sorryAx"),
                    good.replace("propext", "Quot.sound, Quot.sound"), good + "unexpected"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                c.reports(bad, ["A"])

    def test_manifest(self):
        tracked = {c.MANIFEST, "VERSION"}
        digest = c.hashlib.sha256((c.ROOT / "VERSION").read_bytes()).hexdigest()
        good = f"{digest}  VERSION\n"
        c.manifest(good, tracked)
        for bad in ("", good * 2, good.replace("VERSION", "other"), "0" * 64 + "  VERSION\n"):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                c.manifest(bad, tracked)


if __name__ == "__main__":
    unittest.main()
