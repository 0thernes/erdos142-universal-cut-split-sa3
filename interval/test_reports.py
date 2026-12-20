"""Mutation tests for the interval replay. Run from the repository root."""
import unittest
from replay_bridge import check_reports


class ReportTests(unittest.TestCase):
    def setUp(self):
        self.output = ("'ScalarWitness.total' depends on axioms: [propext,\n"
                       " Classical.choice,\n Quot.sound]\n"
                       "'ScalarWitness.necessary' does not depend on any axioms")

    def verify(self, text):
        check_reports(text, "ScalarWitness", ["total", "necessary"])

    def test_standard(self):
        self.verify(self.output)

    def test_reject(self):
        for text in (
            self.output.replace("propext", "sorryAx"),
            self.output.replace("Quot.sound", "propext"),
            self.output.replace("ScalarWitness.", "ScalarWitnessX"),
            self.output.replace("necessary", "total"),
            self.output.splitlines()[-1],
            self.output + "\n" + self.output,
            "warning\n" + self.output,
            self.output.replace("depends on axioms:", "depends on other axioms:"),
        ):
            with self.subTest(text=text), self.assertRaises(RuntimeError):
                self.verify(text)


if __name__ == "__main__":
    unittest.main()
