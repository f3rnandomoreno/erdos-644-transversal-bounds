"""Run the independent checks and confirm that all negative controls fire."""
from pathlib import Path
import subprocess
import sys


TESTS = {
    "covers": ("25 covers passed, 177 pairs, 286 assignments.", 5, 0),
    "reduction": ("All reduction checks passed.", 7, 103),
    "marking": ("PASS seven cuts with rounding", 4, 6),
    "colours": ("43980 assignments, 440427 pairs.", 1, 0),
    "eight": ("420225 inequalities on 28015 profiles.", 2, 0),
}


def main():
    directory = Path(__file__).resolve().parent
    controls = 0
    for name, (marker, expected_negative, expected_pass) in TESTS.items():
        result = subprocess.run(
            [sys.executable, "-B", str(directory / (name + ".py"))],
            stdout=subprocess.PIPE, text=True, check=True,
        )
        lines = result.stdout.splitlines()
        negative = sum(line.strip().lower().startswith("detected ") for line in lines)
        passed = sum(line.startswith("PASS ") for line in lines)
        if marker not in result.stdout or (negative, passed) != (expected_negative, expected_pass):
            raise AssertionError((name, result.stdout))
        controls += negative
        print(f"{name}: {marker}  ({negative} negative controls)")
    print(f"All {len(TESTS)} checks passed. Detected {controls} deliberate changes.")


if __name__ == "__main__":
    main()
