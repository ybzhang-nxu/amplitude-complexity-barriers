"""Run the four independent exact checks. Each script also runs on its own."""

from pathlib import Path
import subprocess
import sys


def main():
    checks = Path(__file__).resolve().parent / "verification"
    for name in (
        "check_cut_isolation.py",
        "check_nine_point_residue.py",
        "check_mhv_det_and_k4_tensor.py",
        "check_su3_fourier.py",
    ):
        script = checks / name
        print(f"\n{script.name}", flush=True)
        subprocess.run([sys.executable, "-I", str(script)], check=True)


if __name__ == "__main__":
    main()
